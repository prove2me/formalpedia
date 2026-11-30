-- Prove2me | Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
-- name    : PolyaBridge.ComplexInverseOperator.apply_vector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:18.49787+00:00
-- url     : https://prove2.me/theorems/3a3f286a-3389-56cb-a5e8-92f952d9b566
-- title:
--   Complex Inverse Operator: apply vector
-- statement:
--   The Complex Inverse Operator construction uses the apply vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8114-L8118
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8114-L8118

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
omit [CompleteSpace H]

theorem PolyaBridge.ComplexInverseOperator.apply_vector (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (f : H) : operator K (domainVector K f) = f := by sorry
