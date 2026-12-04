import LeanVerify.Transitions
namespace LeanVerify
def deepxSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= deepxMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
