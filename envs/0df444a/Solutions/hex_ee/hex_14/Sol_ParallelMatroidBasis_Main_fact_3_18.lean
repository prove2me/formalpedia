-- Prove2me | solution 1 for ParallelMatroidBasis.Main.fact_3_18
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T21:08:49.589559+00:00
-- url     : https://prove2.me/submissions/baab9306-d06c-4fbd-8c46-6bf520be6e97

import Mathlib
import Definitions.hex_a8.hex_f7.Def_ParallelMatroidBasis_Main_KL

noncomputable section
open Classical MeasureTheory
open ParallelMatroidBasis.Main

open InformationTheory

lemma kl_rn_pt (μ ν : Measure Bool) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν)
    (x : Bool) (hx : ν {x} ≠ 0) : μ.rnDeriv ν x = μ {x} / ν {x} := by
  have h1 := Measure.setLIntegral_rnDeriv h {x}
  rw [lintegral_singleton] at h1
  rw [← h1, ENNReal.mul_div_cancel_right hx (measure_ne_top _ _)]

lemma kl_klFun_le (t : ℝ) (ht : 0 ≤ t) : InformationTheory.klFun t ≤ (t - 1) ^ 2 := by
  rw [InformationTheory.klFun_apply]
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simp
  · have := Real.log_le_sub_one_of_pos hpos
    nlinarith [mul_le_mul_of_nonneg_left this hpos.le]

instance kl_fin (c : ℝ) : IsFiniteMeasure (bernoulliLaw c) :=
  ⟨by simp [bernoulliLaw, ENNReal.add_lt_top]⟩

theorem solution (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    klBits (bernoulliLaw a) (bernoulliLaw b) ≤
      ENNReal.ofReal (Real.logb 2 (Real.exp 1) * (a - b) ^ 2 / (b * (1 - b))) := by
  have hb' : 0 < 1 - b := by linarith
  have ha' : 0 ≤ 1 - a := by linarith
  have pt : ∀ c : ℝ, bernoulliLaw c {true} = ENNReal.ofReal c ∧
      bernoulliLaw c {false} = ENNReal.ofReal (1 - c) := by
    intro c; simp [bernoulliLaw]
  have hνt : bernoulliLaw b {true} ≠ 0 := by rw [(pt b).1]; simpa using hb0
  have hνf : bernoulliLaw b {false} ≠ 0 := by rw [(pt b).2]; simpa using hb'
  have hac : bernoulliLaw a ≪ bernoulliLaw b := by
    intro s hs
    have : s = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have := measure_mono (μ := bernoulliLaw b) (Set.singleton_subset_iff.2 hx)
      rw [hs] at this
      cases x
      · exact hνf (le_antisymm this (by simp))
      · exact hνt (le_antisymm this (by simp))
    simp [this]
  unfold klBits
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hint : ∀ f : Bool → ENNReal, ∫⁻ x, f x ∂(bernoulliLaw b) =
      ENNReal.ofReal b * f true + ENNReal.ofReal (1 - b) * f false := by
    intro f
    simp [bernoulliLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  rw [hint, kl_rn_pt _ _ hac true hνt, kl_rn_pt _ _ hac false hνf, (pt a).1, (pt a).2,
    (pt b).1, (pt b).2]
  rw [← ENNReal.ofReal_div_of_pos hb0, ← ENNReal.ofReal_div_of_pos hb',
    ENNReal.toReal_ofReal (div_nonneg ha0 hb0.le), ENNReal.toReal_ofReal (div_nonneg ha' hb'.le)]
  have k1 := klFun_nonneg (div_nonneg ha0 hb0.le)
  have k2 := klFun_nonneg (div_nonneg ha' hb'.le)
  rw [← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_mul hb'.le,
    ← ENNReal.ofReal_add (mul_nonneg hb0.le k1) (mul_nonneg hb'.le k2),
    ← ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  apply ENNReal.ofReal_le_ofReal
  have hl : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [hl]
  have key : b * klFun (a / b) + (1 - b) * klFun ((1 - a) / (1 - b)) ≤ (a - b) ^ 2 / (b * (1 - b)) := by
    have e1 := mul_le_mul_of_nonneg_left (kl_klFun_le _ (div_nonneg ha0 hb0.le)) hb0.le
    have e2 := mul_le_mul_of_nonneg_left (kl_klFun_le _ (div_nonneg ha' hb'.le)) hb'.le
    have : b * (a / b - 1) ^ 2 + (1 - b) * ((1 - a) / (1 - b) - 1) ^ 2 = (a - b) ^ 2 / (b * (1 - b)) := by
      field_simp; ring
    linarith
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [show 1 / Real.log 2 * (a - b) ^ 2 / (b * (1 - b)) = ((a - b) ^ 2 / (b * (1 - b))) / Real.log 2 by ring]
  exact div_le_div_of_nonneg_right key hlog.le
