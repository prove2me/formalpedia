-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:50.959491+00:00
-- url     : https://prove2.me/submissions/a2fd78be-e77e-4b18-a5a4-7fa6375c9003

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_22.hex_88.Thm_PolyaBridge_InverseOperator_dense_domain
public import Theorems.hex_45.hex_cb.Thm_PolyaBridge_InverseOperator_formalAdjoint
public import Theorems.hex_c1.hex_df.Thm_PolyaBridge_InverseOperator_inverse_adjoint_apply
public import Theorems.hex_97.hex_f3.Thm_PolyaBridge_ComplexInverseOperator_inverse_apply
public import Theorems.hex_11.hex_4c.Thm_PolyaBridge_ComplexInverseOperator_dense_domain
public import Theorems.hex_80.hex_c6.Thm_PolyaBridge_ComplexInverseOperator_formalAdjoint
public import Theorems.hex_46.hex_e9.Thm_PolyaBridge_ComplexInverseOperator_inverse_adjoint_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : IsSelfAdjoint (operator K) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro f hf
      rw [domain]
      exact ⟨(operator K).adjoint ⟨f, hf⟩,
        inverse_adjoint_apply K hKinj hKsym hKdense ⟨f, hf⟩⟩
    · intro u v huv
      apply hKinj
      calc
        K ((operator K).adjoint u) = (u : H) :=
          inverse_adjoint_apply K hKinj hKsym hKdense u
        _ = (v : H) := huv
        _ = K (operator K v) := (inverse_apply K hKinj v).symm
  · exact LinearPMap.IsFormalAdjoint.le_adjoint (hT := dense_domain K hKdense)
      (formalAdjoint K hKinj hKsym)
end PolyaBridge.ComplexInverseOperator
