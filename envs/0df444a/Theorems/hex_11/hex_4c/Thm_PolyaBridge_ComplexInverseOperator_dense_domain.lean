-- Prove2me | Theorems.hex_11.hex_4c.Thm_PolyaBridge_ComplexInverseOperator_dense_domain
-- name    : PolyaBridge.ComplexInverseOperator.dense_domain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:12:08.065484+00:00
-- url     : https://prove2.me/theorems/114ca00c-6781-582e-bf34-348fe0140ccb
-- title:
--   Complex Inverse Operator: dense domain
-- statement:
--   The Complex Inverse Operator construction uses the dense domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8132-L8135
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8132-L8135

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

theorem PolyaBridge.ComplexInverseOperator.dense_domain (K : H →L[ℂ] H) (hKdense : DenseRange K) :
    Dense ((operator K).domain : Set H) := by sorry
