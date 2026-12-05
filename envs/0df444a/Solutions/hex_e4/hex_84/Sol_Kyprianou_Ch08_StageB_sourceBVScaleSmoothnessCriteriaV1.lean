-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceBVScaleSmoothnessCriteriaV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:12:39.191665+00:00
-- url     : https://prove2.me/submissions/2ff190d9-5244-4b25-bbdd-7f1a91fb2b96

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_21.hex_90.Thm_Kyprianou_Ch08_StageB_sourceBVDampedScale_smoothness_iff_jumpTailV1
import Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ W : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) (hW : IsQScale ψ q W) :
    (ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) ↔ HasAtomlessNegativeLevyMeasure D.triplet.levyMeasure) ∧
    ∀ n : ℕ, 2 ≤ n → (ContDiffOn ℝ n W (Ioi (0 : ℝ)) ↔
      HasSmoothJumpTail D.triplet.levyMeasure (n - 1)) := by
  have hfin (a : ℝ) (ha : a < 0) : D.triplet.levyMeasure (Iic a) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (D.triplet.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top (neg_pos.mpr ha)).ne ?_
    apply measure_mono
    intro x hx
    have hxa : x ≤ a := hx
    change -a ≤ |x|
    rw [abs_of_neg (hxa.trans_lt ha)]
    exact neg_le_neg hxa
  have h1 := sourceBVDampedScale_smoothness_iff_jumpTailV1 Ω P D ψ W hψ hBV q hq hW 0
  simp only [Nat.cast_zero, zero_add, contDiffOn_zero] at h1
  refine ⟨h1.trans (negativeTailContinuousIffAtomlessV1 D.triplet.levyMeasure D.negativeJumps hfin), ?_⟩
  intro n hn
  have h := sourceBVDampedScale_smoothness_iff_jumpTailV1 Ω P D ψ W hψ hBV q hq hW (n-1)
  rwa [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hn)] at h
