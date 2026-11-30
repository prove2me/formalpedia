-- Prove2me | Theorems.hex_0c.hex_07.Thm_PolyaBridge_InverseOperator_denseRange_of_symmetric_injective
-- name    : PolyaBridge.InverseOperator.denseRange_of_symmetric_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:32.536135+00:00
-- url     : https://prove2.me/theorems/0c07569f-612b-5ad3-9a1d-22a3ef495622
-- title:
--   Inverse Operator: dense Range of symmetric injective
-- statement:
--   The Inverse Operator construction uses the dense Range of symmetric injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4898-L4904
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4898-L4904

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
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

theorem PolyaBridge.InverseOperator.denseRange_of_symmetric_injective (K : H →L[ℝ] H)
    (hKsym : K.IsSymmetric) (hKinj : Function.Injective K) : DenseRange K := by sorry
