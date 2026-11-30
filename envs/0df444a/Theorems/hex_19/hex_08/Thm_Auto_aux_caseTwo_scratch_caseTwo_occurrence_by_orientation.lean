-- Prove2me | Theorems.hex_19.hex_08.Thm_Auto_aux_caseTwo_scratch_caseTwo_occurrence_by_orientation
-- name    : Auto.aux_caseTwo.scratch_caseTwo_occurrence_by_orientation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:02.843069+00:00
-- url     : https://prove2.me/theorems/190871ce-8e59-53c1-b27c-3584d84e474c
-- title:
--   aux case Two: scratch case Two occurrence by orientation
-- statement:
--   Combines a pair of orientation-specific Case-2 occurrence estimates without losing
--   multiset multiplicities.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9356-L9381
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9356-L9381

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

theorem Auto.aux_caseTwo.scratch_caseTwo_occurrence_by_orientation
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (q : SequencePair × Fin 2)
    (hq : q ∈ P) (R : ℝ → ℝ) (D : ℝ)
    (S : SequencePair × Fin 2 → ℝ)
    (hzero : q.2 = 0 →
      (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q)
    (hone : q.2 = 1 →
      (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q) :
    (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q := by sorry
