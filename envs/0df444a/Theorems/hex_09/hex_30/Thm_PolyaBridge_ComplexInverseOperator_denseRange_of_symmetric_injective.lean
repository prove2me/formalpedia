-- Prove2me | Theorems.hex_09.hex_30.Thm_PolyaBridge_ComplexInverseOperator_denseRange_of_symmetric_injective
-- name    : PolyaBridge.ComplexInverseOperator.denseRange_of_symmetric_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:42.382616+00:00
-- url     : https://prove2.me/theorems/093010c6-3497-5976-8b4b-e9b1dcdda60d
-- title:
--   Complex Inverse Operator: dense Range of symmetric injective
-- statement:
--   The Complex Inverse Operator construction uses the dense Range of symmetric injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8137-L8143
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8137-L8143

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

theorem PolyaBridge.ComplexInverseOperator.denseRange_of_symmetric_injective (K : H →L[ℂ] H)
    (hKsym : K.IsSymmetric) (hKinj : Function.Injective K) : DenseRange K := by sorry
