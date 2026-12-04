import LeanVerify.Invariants
namespace LeanVerify
theorem deepx_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : deepxMint st amt val = none := by
  simp [deepxMint, hLock]

theorem deepx_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * deepxUnitCostWei) : deepxMint st amt val = none := by
  unfold deepxMint
  simp [Nat.not_le_of_lt hUnder]

theorem deepx_zero_owner_rejected (st : ContractState) :
    deepxAcceptOwner st 0 = none := by
  simp [deepxAcceptOwner]
end LeanVerify
