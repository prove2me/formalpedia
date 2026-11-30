-- Prove2me | Theorems.hex_46.hex_e9.Thm_PolyaBridge_ComplexInverseOperator_inverse_adjoint_apply
-- name    : PolyaBridge.ComplexInverseOperator.inverse_adjoint_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:50.115163+00:00
-- url     : https://prove2.me/theorems/46e92818-9227-5c1a-b713-b38eb6408698
-- title:
--   Complex Inverse Operator: inverse adjoint apply
-- statement:
--   The Complex Inverse Operator construction uses the inverse adjoint apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8155-L8167
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8155-L8167

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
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

theorem PolyaBridge.ComplexInverseOperator.inverse_adjoint_apply (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K)
    (u : (operator K).adjoint.domain) : K ((operator K).adjoint u) = (u : H) := by sorry
