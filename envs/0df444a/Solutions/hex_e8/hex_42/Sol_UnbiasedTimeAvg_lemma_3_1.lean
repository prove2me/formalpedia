-- Prove2me | solution 1 for UnbiasedTimeAvg.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:40:37.704199+00:00
-- url     : https://prove2.me/submissions/4668f68a-707b-43c9-86a9-93eddf2c787c

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_39.hex_73.Def_UnbiasedTimeAvg_timeAvgEstimator
import Definitions.hex_7e.hex_54.Def_UnbiasedTimeAvg_levelEstimator
import Theorems.hex_64.hex_c2.Thm_UnbiasedTimeAvg_eq_E_1
import Theorems.hex_40.hex_53.Thm_UnbiasedTimeAvg_lemma_E_1

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma sqrt_variance_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (variance (fun ω => X ω + Y ω) P) ≤
      Real.sqrt (variance X P) + Real.sqrt (variance Y P) := by
  set μX : ℝ := ∫ ω, X ω ∂P
  set μY : ℝ := ∫ ω, Y ω ∂P
  let Xc : Ω → ℝ := fun ω => X ω - μX
  let Yc : Ω → ℝ := fun ω => Y ω - μY
  have hXc : MemLp Xc 2 P := hX.sub (memLp_const μX)
  have hYc : MemLp Yc 2 P := hY.sub (memLp_const μY)
  have hvarX : variance X P = ∫ ω, (Xc ω) ^ 2 ∂P := by
    rw [variance_eq_integral hX.aemeasurable]
  have hvarY : variance Y P = ∫ ω, (Yc ω) ^ 2 ∂P := by
    rw [variance_eq_integral hY.aemeasurable]
  have hvarXY : variance (fun ω => X ω + Y ω) P = ∫ ω, (Xc ω + Yc ω) ^ 2 ∂P := by
    have hXY : MemLp (fun ω => X ω + Y ω) 2 P := hX.add hY
    rw [variance_eq_integral hXY.aemeasurable]
    have hmean : ∫ ω, (X ω + Y ω) ∂P = μX + μY :=
      integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)
    rw [hmean]
    congr 1
    funext ω
    simp only [Xc, Yc]
    ring
  have hint_sqX : Integrable (fun ω => (Xc ω) ^ 2) P := hXc.integrable_sq
  have hint_sqY : Integrable (fun ω => (Yc ω) ^ 2) P := hYc.integrable_sq
  have hint_mul : Integrable (fun ω => Xc ω * Yc ω) P := hXc.integrable_mul hYc
  have hexpand : ∫ ω, (Xc ω + Yc ω) ^ 2 ∂P =
      (∫ ω, (Xc ω) ^ 2 ∂P) + 2 * (∫ ω, Xc ω * Yc ω ∂P) + ∫ ω, (Yc ω) ^ 2 ∂P := by
    have hpt : (fun ω => (Xc ω + Yc ω) ^ 2) =
        fun ω => ((Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
      funext ω; ring
    have hint1 : Integrable (fun ω => (Xc ω) ^ 2 + 2 * (Xc ω * Yc ω)) P :=
      hint_sqX.add (hint_mul.const_mul 2)
    rw [hpt, integral_add hint1 hint_sqY, integral_add hint_sqX (hint_mul.const_mul 2),
      integral_const_mul]
  have hcs : ∫ ω, Xc ω * Yc ω ∂P ≤
      Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) := by
    set a : ℝ := ∫ ω, (Xc ω) ^ 2 ∂P
    set b : ℝ := ∫ ω, Xc ω * Yc ω ∂P
    set c : ℝ := ∫ ω, (Yc ω) ^ 2 ∂P
    have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
    have hc : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c := fun t => by
      have h1 : 0 ≤ ∫ ω, (t * Xc ω - Yc ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
      have h2 : ∫ ω, (t * Xc ω - Yc ω) ^ 2 ∂P = a * t ^ 2 - 2 * b * t + c := by
        have hpt : (fun ω => (t * Xc ω - Yc ω) ^ 2) =
            fun ω => (t ^ 2 * (Xc ω) ^ 2 - (2 * t) * (Xc ω * Yc ω)) + (Yc ω) ^ 2 := by
          funext ω; ring
        have hint1 : Integrable (fun ω => t ^ 2 * (Xc ω) ^ 2 - (2 * t) * (Xc ω * Yc ω)) P :=
          (hint_sqX.const_mul _).sub (hint_mul.const_mul _)
        rw [hpt, integral_add hint1 hint_sqY,
          integral_sub (hint_sqX.const_mul _) (hint_mul.const_mul _),
          integral_const_mul, integral_const_mul]
        ring
      linarith
    have hb2 : b ^ 2 ≤ a * c := by
      by_cases ha0 : a = 0
      · by_contra hgt
        push Not at hgt
        have hb0 : b ≠ 0 := by
          intro h; rw [h, ha0] at hgt; norm_num at hgt
        have := hquad ((c + 1) / (2 * b))
        rw [ha0] at this
        have hcalc : 0 * ((c + 1) / (2 * b)) ^ 2 - 2 * b * ((c + 1) / (2 * b)) + c = -1 := by
          field_simp; ring
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have := hquad (b / a)
        have hcalc : a * (b / a) ^ 2 - 2 * b * (b / a) + c = (a * c - b ^ 2) / a := by
          field_simp; ring
        rw [hcalc, div_nonneg_iff] at this
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hle : b ≤ Real.sqrt (a * c) := by
      calc b ≤ |b| := le_abs_self b
        _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hb2
    rwa [Real.sqrt_mul ha] at hle
  rw [hvarXY, hvarX, hvarY, hexpand]
  have h1 : 0 ≤ Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨h1, ?_⟩
  have hsqX : Real.sqrt (∫ ω, (Xc ω) ^ 2 ∂P) ^ 2 = ∫ ω, (Xc ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hsqY : Real.sqrt (∫ ω, (Yc ω) ^ 2 ∂P) ^ 2 = ∫ ω, (Yc ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  nlinarith

private lemma memLp_timeAvgEstimator
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ} {x₀ : F}
    (hM : ChainModel P U g f x₀) (b k : ℕ) :
    MemLp (timeAvgEstimator g x₀ U f b k) 2 P := by
  have hsum : MemLp (fun ω => ∑ i ∈ Finset.Ico b k, f (coupledChain g x₀ U i 0 ω)) 2 P := by
    simpa [Finset.sum_apply] using memLp_finsetSum (Finset.Ico b k) fun i _ => hM.memLp_f i
  exact hsum.const_mul _

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b b' k : ℕ) (hk : 1 ≤ k) (hbb' : b ≤ b') (hb' : 2 * b' ≤ k) :
    variance (levelEstimator g x₀ U f b' k 0) P
      ≤ 796 * (nuBar ν 0) ^ 2 / (k : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ((b' : ℝ) - b)
        + variance (timeAvgEstimator g x₀ U f b k) P := by
  have hnu_nonneg : 0 ≤ nuBar ν 0 := tsum_nonneg fun _ => Real.sqrt_nonneg _
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdiff_nonneg : (0 : ℝ) ≤ (b' : ℝ) - b := by
    have : (b : ℝ) ≤ b' := Nat.cast_le.mpr hbb'
    linarith
  have h2diff_le_k : 2 * ((b' : ℝ) - b) ≤ k := by
    have : 2 * b' ≤ k := hb'
    have : (2 : ℝ) * b' ≤ k := by exact_mod_cast this
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  have hL0_memLp : MemLp (levelEstimator g x₀ U f b' k 0) 2 P := by
    have : levelEstimator g x₀ U f b' k 0 = timeAvgEstimator g x₀ U f b' k := by
      funext ω; simp [levelEstimator, timeAvgEstimator]
    rw [this]
    exact memLp_timeAvgEstimator hM b' k
  have hfk_memLp : MemLp (timeAvgEstimator g x₀ U f b k) 2 P :=
    memLp_timeAvgEstimator hM b k
  have hsplit : levelEstimator g x₀ U f b' k 0 =
      fun ω => (levelEstimator g x₀ U f b' k 0 ω - timeAvgEstimator g x₀ U f b k ω) +
        timeAvgEstimator g x₀ U f b k ω := by
    funext ω; ring
  have hstd_add : Real.sqrt (variance (levelEstimator g x₀ U f b' k 0) P) ≤
      Real.sqrt (variance (fun ω => levelEstimator g x₀ U f b' k 0 ω -
        timeAvgEstimator g x₀ U f b k ω) P) +
      Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P) := by
    conv_lhs => rw [hsplit]
    exact sqrt_variance_add_le (hL0_memLp.sub hfk_memLp) hfk_memLp
  have hE1 := lemma_E_1 hM hA1 b b' k hk hbb' hb'
  have hEqE1 := eq_E_1 hM hA1 b k hk (by omega)
  have hstd_le : Real.sqrt (variance (levelEstimator g x₀ U f b' k 0) P) ≤
      25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b) +
      Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P) :=
    hstd_add.trans (add_le_add hE1 le_rfl)
  have hvar_le : variance (levelEstimator g x₀ U f b' k 0) P ≤
      (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b) +
        Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P)) ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hstd_le
    rw [Real.mul_self_sqrt (variance_nonneg _ _)] at hsq
    simpa [sq] using hsq
  have hsq_var : Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P) ^ 2 =
      variance (timeAvgEstimator g x₀ U f b k) P :=
    Real.sq_sqrt (variance_nonneg _ _)
  have hk32 : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt k := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hdiff_bound : (b' : ℝ) - b ≤ Real.sqrt k / Real.sqrt 2 * Real.sqrt ((b' : ℝ) - b) := by
    have h1 : Real.sqrt ((b' : ℝ) - b) ≤ Real.sqrt k / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      rw [← Real.sqrt_mul hdiff_nonneg]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (b' : ℝ) - b = Real.sqrt ((b' : ℝ) - b) * Real.sqrt ((b' : ℝ) - b) :=
          (Real.mul_self_sqrt hdiff_nonneg).symm
      _ ≤ (Real.sqrt k / Real.sqrt 2) * Real.sqrt ((b' : ℝ) - b) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hsq_diff : Real.sqrt ((b' : ℝ) - b) ^ 2 = (b' : ℝ) - b := Real.sq_sqrt hdiff_nonneg
  have hterm1 : (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) ^ 2 ≤
      625 / Real.sqrt 2 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) := by
    have heq : (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) ^ 2 =
        625 * (nuBar ν 0) ^ 2 / (k : ℝ) ^ 2 * ((b' : ℝ) - b) := by
      rw [mul_pow, hsq_diff]; ring
    rw [heq]
    have hstep := mul_le_mul_of_nonneg_left hdiff_bound
      (show 0 ≤ 625 * (nuBar ν 0) ^ 2 / (k : ℝ) ^ 2 by positivity)
    have hsimp : 625 * (nuBar ν 0) ^ 2 / (k : ℝ) ^ 2 * (Real.sqrt k / Real.sqrt 2 * Real.sqrt ((b' : ℝ) - b)) =
        625 / Real.sqrt 2 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) := by
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hsk_ne : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (le_of_lt hk_pos)
      field_simp
      rw [hsk2]
    linarith
  have hterm2 : 2 * (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) *
      Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P) ≤
      250 * Real.sqrt 2 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) := by
    have hcoef_nonneg : 0 ≤ 2 * (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hEqE1 hcoef_nonneg
    have hsimp : 2 * (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) *
        (5 * Real.sqrt 2 * nuBar ν 0 / Real.sqrt k) =
        250 * Real.sqrt 2 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) := by
      ring
    linarith
  have hconst : 625 / Real.sqrt 2 + 250 * Real.sqrt 2 ≤ 796 := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [div_add' _ _ _ (ne_of_gt hs2_pos), div_le_iff₀ hs2_pos]
    nlinarith [hs2_sq, hs2_pos]
  have hfactor_nonneg : 0 ≤ (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) := by
    positivity
  have hcomb : (625 / Real.sqrt 2 + 250 * Real.sqrt 2) *
      ((nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b)) ≤
      796 * ((nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b)) :=
    mul_le_mul_of_nonneg_right hconst hfactor_nonneg
  rw [hk32]
  have hexp : (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b) +
      Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P)) ^ 2 =
      (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) ^ 2 +
      2 * (25 * nuBar ν 0 / k * Real.sqrt ((b' : ℝ) - b)) *
        Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P) +
      variance (timeAvgEstimator g x₀ U f b k) P := by
    nlinarith [hsq_var]
  have hring1 : 625 / Real.sqrt 2 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) +
      250 * Real.sqrt 2 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) =
      (625 / Real.sqrt 2 + 250 * Real.sqrt 2) *
        ((nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b)) := by ring
  have hring2 : 796 * ((nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b)) =
      796 * (nuBar ν 0) ^ 2 / ((k : ℝ) * Real.sqrt k) * Real.sqrt ((b' : ℝ) - b) := by ring
  linarith
