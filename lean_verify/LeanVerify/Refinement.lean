import LeanVerify.Correctness
namespace LeanVerify
def deepxInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (deepxMint deepxInit 2 (2 * deepxUnitCostWei)).isSome = true := by decide
example : deepxMint { deepxInit with locked := 2 } 1 deepxUnitCostWei = none := by decide
example : deepxAcceptOwner deepxInit 0 = none := by decide
end LeanVerify
