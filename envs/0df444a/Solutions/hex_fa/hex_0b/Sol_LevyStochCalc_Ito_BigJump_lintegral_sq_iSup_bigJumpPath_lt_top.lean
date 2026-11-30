-- Prove2me | solution 1 for LevyStochCalc.Ito.BigJump.lintegral_sq_iSup_bigJumpPath_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:28:13.921205+00:00
-- url     : https://prove2.me/submissions/7f606ca1-15bb-4e48-9866-d0934c179acc

import Definitions.hex_09.hex_d1.Def_LevyStochCalc_Ito_BigJumpDiffusion_F002
import Theorems.hex_60.hex_35.Thm_LevyStochCalc_Probability_iSup_enorm_eq_iSup_dyadicRunMax
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open LevyStochCalc.Poisson.Compensated
namespace LevyStochCalc.Ito.Setting
universe v
variable {n d : ℕ} {E : Type v}
end LevyStochCalc.Ito.Setting
namespace LevyStochCalc.Ito.BigJump
universe u v
open LevyStochCalc.Ito.Setting LevyStochCalc.Ito.SmallJump
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
variable {n d : ℕ}
section Path
variable {W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d}
  {N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν}
  {coeffs : JumpDiffusionCoeffs n d E} {x₀ : Fin n → ℝ} {X : JumpDiffusion W N coeffs x₀}
variable (S : SdeData X) {A : Set E} (hA : MeasurableSet A)
  (hℱ0 : ∀ t : ℝ, t ≤ 0 → S.ℱ.rightCont 0 ≤ S.ℱ.rightCont t)
  (hnull0 : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[S.ℱ 0] s)
theorem _root_.solution {T : ℝ} (hT : 0 < T) :
    ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ) T,
      ∑ i, (‖bigJumpPath S hA hℱ0 hnull0 (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) ∂P < ⊤ := by
  classical
  set B : Ω → ℝ≥0∞ := fun ω => ∑ i : Fin n, (⨆ m, (‖Probability.dyadicRunMax
    (cutJumpIntegral S hA hℱ0 hnull0 i) T m ω‖₊ : ℝ≥0∞)) ^ 2 with hBdef
  have hBmeas : Measurable B :=
    Finset.measurable_sum _ fun i _ =>
      (Measurable.iSup fun m => Probability.measurable_enorm_dyadicRunMax
        (fun t => measurable_cutJumpIntegral S hA hℱ0 hnull0 i t) T m).pow_const 2
  have hcut : ∀ (ω : Ω) (i : Fin n) (t : Set.Icc (0 : ℝ) T),
      (‖cutJumpIntegral S hA hℱ0 hnull0 i (t : ℝ) ω‖₊ : ℝ≥0∞)
        ≤ ⨆ m, (‖Probability.dyadicRunMax
            (cutJumpIntegral S hA hℱ0 hnull0 i) T m ω‖₊ : ℝ≥0∞) := by
    intro ω i t
    rw [← Probability.iSup_enorm_eq_iSup_dyadicRunMax hT.le
      (fun r => rightContinuous_cutJumpIntegral S hA hℱ0 hnull0 i ω r)]
    exact le_iSup (fun u : Set.Icc (0 : ℝ) T =>
      (‖cutJumpIntegral S hA hℱ0 hnull0 i (u : ℝ) ω‖₊ : ℝ≥0∞)) t
  have hstep : ∀ ω : Ω,
      (⨆ t : Set.Icc (0 : ℝ) T, ∑ i, (‖bigJumpPath S hA hℱ0 hnull0 (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2)
        ≤ 2 * (⨆ t : Set.Icc (0 : ℝ) T, ∑ i, (‖X.X (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) + 2 * B ω := by
    intro ω
    refine iSup_le fun t => ?_
    have hterm : ∀ i : Fin n,
        (‖bigJumpPath S hA hℱ0 hnull0 (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2
          ≤ 2 * ((‖X.X (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2
            + (⨆ m, (‖Probability.dyadicRunMax
                (cutJumpIntegral S hA hℱ0 hnull0 i) T m ω‖₊ : ℝ≥0∞)) ^ 2) := by
      intro i
      refine le_trans (LevyStochCalc.Brownian.Ito.sq_nnnorm_sub_le_two_mul _ _) ?_
      exact mul_le_mul' le_rfl (add_le_add le_rfl (pow_le_pow_left' (hcut ω i t) 2))
    calc ∑ i, (‖bigJumpPath S hA hℱ0 hnull0 (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2
        ≤ ∑ i : Fin n, 2 * ((‖X.X (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2
            + (⨆ m, (‖Probability.dyadicRunMax
                (cutJumpIntegral S hA hℱ0 hnull0 i) T m ω‖₊ : ℝ≥0∞)) ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * (∑ i, (‖X.X (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) + 2 * B ω := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, hBdef]
      _ ≤ 2 * (⨆ u : Set.Icc (0 : ℝ) T, ∑ i, (‖X.X (u : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) + 2 * B ω := by
          gcongr
          exact le_iSup (fun u : Set.Icc (0 : ℝ) T =>
            ∑ i, (‖X.X (u : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) t
  calc ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ) T,
        ∑ i, (‖bigJumpPath S hA hℱ0 hnull0 (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) ∂P
      ≤ ∫⁻ ω, (2 * (⨆ t : Set.Icc (0 : ℝ) T, ∑ i, (‖X.X (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2)
          + 2 * B ω) ∂P := lintegral_mono hstep
    _ = 2 * (∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ) T, ∑ i, (‖X.X (t : ℝ) ω i‖₊ : ℝ≥0∞) ^ 2) ∂P)
          + 2 * ∫⁻ ω, B ω ∂P := by
        rw [lintegral_add_right _ (hBmeas.const_mul 2),
          lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
          lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (X.sup_L2 T hT), ?_⟩
        refine ENNReal.mul_lt_top (by norm_num) ?_
        rw [hBdef, lintegral_finsetSum _ fun i _ =>
          (Measurable.iSup fun m => Probability.measurable_enorm_dyadicRunMax
            (fun r => measurable_cutJumpIntegral S hA hℱ0 hnull0 i r) T m).pow_const 2]
        exact ENNReal.sum_lt_top.mpr fun i _ =>
          lintegral_sq_iSup_cutJumpIntegral_lt_top S hA hℱ0 hnull0 i hT
end Path
section Diffusion
variable {W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d}
  {N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν}
  {coeffs : JumpDiffusionCoeffs n d E} {x₀ : Fin n → ℝ} {X : JumpDiffusion W N coeffs x₀}
end Diffusion
end LevyStochCalc.Ito.BigJump
