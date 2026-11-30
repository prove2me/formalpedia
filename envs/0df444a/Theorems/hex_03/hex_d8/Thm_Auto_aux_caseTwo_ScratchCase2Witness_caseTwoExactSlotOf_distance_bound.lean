-- Prove2me | Theorems.hex_03.hex_d8.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoExactSlotOf_distance_bound
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoExactSlotOf_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:59:35.314496+00:00
-- url     : https://prove2.me/theorems/03d8fe1e-95b1-50a2-a984-45361760c25b
-- title:
--   Scratch Case2 Witness: case Two Exact Slot Of distance bound
-- statement:
--   The three Case 2 orientation-zero outputs, the orientation-one output, and padding all
--   have pair distance at most `2(Δ+h)` once `λ` lies within `Δ+h` of the reference scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10209-L10305
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10209-L10305

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoExactSlotOf_distance_bound {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (h : ℕ)
    (hlam : WithinSequenceDistance (γ.scales i 1) lam (geometricDelta γ + h))
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (r : Fin 5) :
    sequencePairDistance (caseTwoExactSlotOf lam q r).1 ≤
      ((2 * (geometricDelta γ + h) : ℕ) : WithTop ℕ) := by sorry
