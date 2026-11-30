-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.upper_success_of_mse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:50:05.487218+00:00
-- url     : https://prove2.me/submissions/06ff343e-eaf6-485d-ac96-f07529c31618

import Theorems.hex_ea.hex_44.Thm_WangRenyiEntropy_Noninteger_relative_mse

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger

namespace UPPERAux

lemma clip_close (lo hi F z : ℝ) (h1 : lo ≤ F) (h2 : F ≤ hi) :
    |max lo (min hi z) - F| ≤ |z - F| := by
  rcases le_total z hi with hz | hz
  · rw [min_eq_right hz]
    rcases le_total lo z with hl | hl
    · rw [max_eq_right hl]
    · rw [max_eq_left hl, abs_le]
      have := neg_abs_le (z - F)
      constructor <;> linarith [abs_nonneg (z - F)]
  · rw [min_eq_left hz, max_eq_right (h1.trans h2), abs_le]
    rw [abs_of_nonneg (by linarith : 0 ≤ z - F)]
    constructor <;> linarith

lemma log_one_add_abs (x : ℝ) (hx : |x| < 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx' := abs_lt.mp hx
  have hy : 0 < 1 + x := by linarith
  have hu := Real.log_le_sub_one_of_pos hy
  have hl := Real.one_sub_inv_le_log_of_pos hy
  rw [abs_le]
  constructor
  · have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this] at hl
    rcases le_total 0 x with h0 | h0
    · have : 0 ≤ x / (1 + x) := div_nonneg h0 hy.le
      linarith [abs_nonneg x]
    · rw [abs_of_nonpos h0]
      have : 2 * x ≤ x / (1 + x) := by
        rw [le_div_iff₀ hy]; nlinarith
      linarith
  · linarith [le_abs_self x, abs_nonneg x]

lemma powerSum_bounds (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) (d : ℕ) (hd : 1 ≤ d) (p : Law d) :
    clipLower α d ≤ powerSum α p ∧ powerSum α p ≤ clipUpper α d := by
  obtain ⟨hp0, hp1⟩ := p.2
  have hple : ∀ i, p.val i ≤ 1 := fun i => by
    rw [← hp1]; exact Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hcard : ((Finset.univ : Finset (Fin d)).card : ℝ) = d := by simp
  unfold clipLower clipUpper powerSum
  simp only [Real.rpow_eq_pow]
  by_cases hlt : α < 1
  · simp only [if_pos hlt]
    constructor
    · rw [← hp1]
      apply Finset.sum_le_sum; intro i _
      have := Real.rpow_le_rpow_of_exponent_ge' (hp0 i) (hple i) hα0.le hlt.le
      simpa using this
    · have hp : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
        (f := fun i => p.val i ^ α) hp (fun i _ => Real.rpow_nonneg (hp0 i) _)
      simp only [hcard] at key
      have hsimp : ∀ i, (p.val i ^ α) ^ (1 / α) = p.val i := fun i => by
        rw [← Real.rpow_mul (hp0 i), mul_one_div_cancel hα0.ne', Real.rpow_one]
      simp only [hsimp, hp1, mul_one] at key
      have hS : 0 ≤ ∑ i, p.val i ^ α := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hp0 i) _)
      have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) key hα0.le
      rw [← Real.rpow_mul hS, one_div_mul_cancel hα0.ne', Real.rpow_one,
        ← Real.rpow_mul hdpos.le] at this
      convert this using 2
      field_simp
  · simp only [if_neg hlt]
    have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hα1)
    constructor
    · have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
        (f := fun i => p.val i) hgt.le (fun i _ => hp0 i)
      simp only [hcard, hp1, Real.one_rpow] at key
      have h2 : (d : ℝ) ^ (1 - α) * (d : ℝ) ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hdpos]; simp
      have hpos : 0 < (d : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hdpos _
      calc (d : ℝ) ^ (1 - α) = (d : ℝ) ^ (1 - α) * 1 := by ring
        _ ≤ (d : ℝ) ^ (1 - α) * ((d : ℝ) ^ (α - 1) * ∑ i, p.val i ^ α) := by gcongr
        _ = ∑ i, p.val i ^ α := by rw [← mul_assoc, h2, one_mul]
    · rw [← hp1]
      apply Finset.sum_le_sum; intro i _
      have := Real.rpow_le_rpow_of_exponent_ge' (hp0 i) (hple i) zero_le_one hgt.le
      simpa using this

lemma entropy_eq (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) {d : ℕ} (p : Law d) :
    entropy α p = Real.log (powerSum α p) / (1 - α) := by
  unfold entropy QAlgorithms.Papers.Independent.Advance50.P23.classicalRenyi powerSum
  rw [if_neg hα1]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [h]; show (0:ℝ) = (0:ℝ) ^ α; rw [Real.zero_rpow hα0.ne']
  · rfl

end UPPERAux

open UPPERAux in
theorem solution (α c : ℝ) (hα : NonintegerOrder α)
    (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (n δ : ℝ) (hn : 0 < n) (hδ : 0 < δ)
    (hsmall : (estimatorConstant α c) ^ 4 *
      (Real.rpow d (max 2 (2 * α)) / Real.rpow (n * logScale d) (2 * α) +
        if 1 / 2 < α then Real.rpow d |1 - 1 / α| / n else 0) ≤
        δ * min 1 (|1 - α| ^ 2) * ε ^ 2 / 4) :
    ∀ p : Law d, ENNReal.ofReal (1 - δ) ≤ (twoBatchLaw n p)
        {xy | |entropyEstimate α n d Q xy - entropy α p| ≤ ε} := by
  intro p
  have hα0 : 0 < α := hα.1
  have hα1 : α ≠ 1 := by simpa using hα.2 1
  obtain ⟨hint, hle⟩ := relative_mse α c hα hc d hd Q hQ n hn p
  have hFb := powerSum_bounds α hα0 hα1 d hd p
  set F := powerSum α p with hFdef
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : 0 < clipLower α d := by
    unfold clipLower; split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos hdpos _
  have hFpos : 0 < F := lt_of_lt_of_le hlo hFb.1
  have h1a : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  set s := min 1 (|1 - α| ^ 2) with hs
  have hspos : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ |1 - α| ^ 2 := min_le_right _ _
  set t := s * ε ^ 2 / 4 with ht
  have htpos : 0 < t := by positivity
  set μ := twoBatchLaw n p with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]; unfold twoBatchLaw countLaw; infer_instance
  set R : (Fin d → ℕ) × (Fin d → ℕ) → ℝ :=
    fun xy => ((powerEstimate α n d Q xy - F) / F) ^ 2 with hR
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := R)
    (ae_of_all _ (fun _ => sq_nonneg _)) hint t
  have hreal : μ.real {xy | t ≤ R xy} ≤ δ := by
    have : t * μ.real {xy | t ≤ R xy} ≤ δ * t := by
      calc _ ≤ _ := hM
        _ ≤ _ := hle
        _ ≤ δ * s * ε ^ 2 / 4 := hsmall
        _ = δ * t := by rw [ht]; ring
    nlinarith
  have hfin : μ {xy | t ≤ R xy} ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsub : {xy | t ≤ R xy}ᶜ ⊆ {xy | |entropyEstimate α n d Q xy - entropy α p| ≤ ε} := by
    intro xy hxy
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hxy ⊢
    set z := powerEstimate α n d Q xy
    set G := clippedPowerEstimate α n d Q xy with hG
    have hGF : |G - F| ≤ |z - F| := clip_close _ _ F z hFb.1 hFb.2
    set x := (G - F) / F with hx
    have hx2 : x ^ 2 < t := by
      have : x ^ 2 ≤ R xy := by
        simp only [hR, hx]
        rw [div_pow, div_pow]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [← sq_abs, ← sq_abs (z - F)]
        exact pow_le_pow_left₀ (abs_nonneg _) hGF 2
      linarith
    have h2x : (2 * |x|) ^ 2 < (|1 - α| * ε) ^ 2 := by
      have : (2 * |x|) ^ 2 = 4 * x ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [this, mul_pow]
      have : s * ε ^ 2 ≤ |1 - α| ^ 2 * ε ^ 2 := by gcongr
      linarith
    have h2x' : 2 * |x| < |1 - α| * ε := by
      exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2x
    have hxhalf : |x| < 1 / 2 := by
      have : (2 * |x|) ^ 2 < 1 := by
        have : s * ε ^ 2 ≤ 1 * 1 := by
          gcongr
          · nlinarith
        have h4 : (2 * |x|) ^ 2 = 4 * x ^ 2 := by rw [mul_pow, sq_abs]; ring
        rw [h4]; linarith
      nlinarith [abs_nonneg x]
    have hGpos : G = F * (1 + x) := by
      rw [hx]; field_simp; ring
    have hlogdiff : Real.log G - Real.log F = Real.log (1 + x) := by
      have h1x : 0 < 1 + x := by linarith [(abs_lt.mp hxhalf).1]
      rw [hGpos, Real.log_mul hFpos.ne' h1x.ne']; ring
    have hent : entropyEstimate α n d Q xy = Real.log G / (1 - α) := rfl
    rw [hent, entropy_eq α hα0 hα1 p, ← hFdef, ← sub_div, abs_div, hlogdiff,
      div_le_iff₀ h1a]
    have := log_one_add_abs x hxhalf
    linarith
  have hmeas : MeasurableSet {xy : (Fin d → ℕ) × (Fin d → ℕ) | t ≤ R xy} :=
    MeasurableSet.of_discrete
  calc ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    _ ≤ 1 - μ {xy | t ≤ R xy} := tsub_le_tsub_left hfin _
    _ = μ {xy | t ≤ R xy}ᶜ := (prob_compl_eq_one_sub hmeas).symm
    _ ≤ _ := measure_mono hsub
