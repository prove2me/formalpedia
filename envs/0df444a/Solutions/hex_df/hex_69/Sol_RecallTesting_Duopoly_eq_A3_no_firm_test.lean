-- Prove2me | solution 1 for RecallTesting.Duopoly.eq_A3_no_firm_test
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:45.624814+00:00
-- url     : https://prove2.me/submissions/7eac16eb-9306-4a7b-89d3-0ad9b5760776

import Mathlib
import Definitions.hex_13.hex_d2.Def_RecallTesting_Duopoly_Model

open RecallTesting.Duopoly MeasureTheory

-- The outside-option and indifference cutoffs are s and m, respectively.
private lemma cutoff_demands {l h p q s m : ℝ}
    (hl : 0 < l) (hlh : l < h) (hs : 0 ≤ s) (hsm : s ≤ m) (hm : m ≤ 1)
    (hp : p = s * l) (hq : q - p = m * (h - l)) :
    demand l p h q = m - s ∧ demand h q l p = 1 - m := by
  have viable (t : ℝ) : 0 ≤ t * l - p ↔ s ≤ t := by
    rw [sub_nonneg, hp, mul_le_mul_iff_left₀ hl]
  have low (t : ℝ) : t * h - q < t * l - p ↔ t < m := by
    conv_rhs => rw [← mul_lt_mul_iff_left₀ (sub_pos.mpr hlh)]
    constructor <;> intro ht <;> linarith only [ht, hq]
  have high (t : ℝ) : t * l - p < t * h - q ↔ m < t := by
    conv_rhs => rw [← mul_lt_mul_iff_left₀ (sub_pos.mpr hlh)]
    constructor <;> intro ht <;> linarith only [ht, hq]
  have tie (t : ℝ) (ht : t * l - p = t * h - q) : t = m := by
    exact le_antisymm (le_of_not_gt (fun e => ((high t).2 e).ne ht))
      (le_of_not_gt (fun e => ((low t).2 e).ne ht.symm))
  constructor
  · have pref : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t * l - p ∧ t * h - q < t * l - p}
        = Set.Ico s m := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, viable, low]
      exact ⟨fun ht => ht.2, fun ht => ⟨⟨hs.trans ht.1, ht.2.le.trans hm⟩, ht⟩⟩
    have null : volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t * l - p ∧
        t * l - p = t * h - q} = 0 :=
      measure_mono_null (fun t ht => Set.mem_singleton_iff.mpr (tie t ht.2.2))
        (Real.volume_singleton (a := m))
    rw [demand, pref, null, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hsm)]
    simp
  · have pref : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t * h - q ∧ t * l - p < t * h - q}
        = Set.Ioc m 1 := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc, high]
      refine ⟨fun ht => ⟨ht.2.2, ht.1.2⟩, fun ht => ?_⟩
      have hst := hsm.trans ht.1.le
      exact ⟨⟨hs.trans hst, ht.2⟩, ((viable t).2 hst).trans ((high t).2 ht.1).le, ht.1⟩
    have null : volume {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ t * h - q ∧
        t * h - q = t * l - p} = 0 :=
      measure_mono_null (fun t ht => Set.mem_singleton_iff.mpr (tie t ht.2.2.symm))
        (Real.volume_singleton (a := m))
    rw [demand, pref, null, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hm)]
    simp

private lemma unequal_profits {l h : ℝ} (hl : 0 < l) (hlh : l < h) :
    periodProfit l h = l * h * (h - l) / (4 * h - l) ^ 2 ∧
    periodProfit h l = 4 * h ^ 2 * (h - l) / (4 * h - l) ^ 2 := by
  have hd : 0 < 4 * h - l := by linarith
  have hs : 0 ≤ (h - l) / (4 * h - l) := div_nonneg (sub_nonneg.mpr hlh.le) hd.le
  have hsm : (h - l) / (4 * h - l) ≤ (2 * h - l) / (4 * h - l) :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hm : (2 * h - l) / (4 * h - l) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have prices := cutoff_demands (p := eqPrice l h) (q := eqPrice h l) hl hlh hs hsm hm
    (by simp only [eqPrice, not_lt.mpr hlh.le, hlh, ↓reduceIte]; ring)
    (by simp only [eqPrice, not_lt.mpr hlh.le, hlh, ↓reduceIte]; ring)
  simp only [periodProfit, revenue, prices.1, prices.2]
  simp only [eqPrice, not_lt.mpr hlh.le, hlh, ↓reduceIte]
  rw [← div_self hd.ne', ← sub_div, ← sub_div]
  constructor <;> rw [div_mul_div_comm, sq (4 * h - l)] <;> congr 1 <;> ring

private lemma equal_profit (q : ℝ) : periodProfit q q = 0 := by
  simp [periodProfit, revenue, eqPrice]

private lemma recall_profits {x g : ℝ} (hx : 0 < x) (hg : 0 < g) (hg' : g < 1) :
    periodProfit (x * (1 - g)) x = x * (1 - g) * g / (3 + g) ^ 2 ∧
    periodProfit x (x * (1 - g)) = 4 * x * g / (3 + g) ^ 2 := by
  have h := unequal_profits (mul_pos hx (sub_pos.mpr hg'))
    (mul_lt_of_lt_one_right hx (sub_lt_self 1 hg))
  rw [h.1, h.2, show 4 * x - x * (1 - g) = x * (3 + g) by ring]
  constructor <;> field_simp <;> ring

private lemma scaled_gap (P : Params) (hv : 0 < P.V) (hb : 0 < P.B)
    (hg : 0 < P.γ) (hg' : P.γ < 1) :
    (3 + P.γ) ^ 2 * (payoff P false false - payoff P true false) =
      bNT P * P.θ - (P.V + P.B) * (5 - P.γ) * P.γ * P.θ ^ 2 -
        (3 + P.γ) ^ 2 * (P.V * (P.V + P.B) * P.B / (3 * P.V + 4 * P.B) ^ 2) := by
  have base := (unequal_profits hv (lt_add_of_pos_right P.V hb)).1
  rw [add_sub_cancel_left, show 4 * (P.V + P.B) - P.V = 3 * P.V + 4 * P.B by ring] at base
  have hrec := recall_profits (add_pos hv hb) hg hg'
  simp only [payoff, qual1, qual2, failProb, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte, equal_profit, base, hrec.1, hrec.2, zero_mul, mul_zero, zero_add, add_zero,
    one_mul, sub_zero, bNT]
  generalize P.V * (P.V + P.B) * P.B / (3 * P.V + 4 * P.B) ^ 2 = c
  generalize P.V + P.B = x
  field_simp
  ring

private lemma quadratic_interval (a b c x : ℝ) (ha : 0 < a) :
    0 ≤ b * x - a * x ^ 2 - c ↔
      0 ≤ b ^ 2 - 4 * a * c ∧
      (b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ≤ x ∧
      x ≤ (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) := by
  have hp : 0 < 2 * a := by positivity
  have hs : 0 ≤ b * x - a * x ^ 2 - c ↔ (2 * a * x - b) ^ 2 ≤ b ^ 2 - 4 * a * c := by
    rw [← mul_nonneg_iff_of_pos_left (show 0 < 4 * a by positivity),
      ← sub_nonneg (b := (2 * a * x - b) ^ 2)]
    ring_nf
  rw [hs, div_le_iff₀ hp, le_div_iff₀ hp]
  constructor
  · intro h
    have bound := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs, abs_le] at bound
    exact ⟨(sq_nonneg _).trans h, by linarith only [bound.1], by linarith only [bound.2]⟩
  · rintro ⟨hd, h₁, h₂⟩
    rw [← Real.sqrt_le_sqrt_iff hd, Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem solution (P : Params) (hS : P.Standing) :
    payoff P true false ≤ payoff P false false ↔
      0 ≤ discNT P ∧ thetaNTlo P ≤ P.θ ∧ P.θ ≤ thetaNThi P := by
  obtain ⟨hv, hb, _, _, _, hg, hg', _⟩ := hS
  have hz : 0 < (3 + P.γ) ^ 2 := by positivity
  have ha : 0 < (P.V + P.B) * (5 - P.γ) * P.γ :=
    mul_pos (mul_pos (add_pos hv hb) (by linarith)) hg
  have hd : discNT P = bNT P ^ 2 - 4 * ((P.V + P.B) * (5 - P.γ) * P.γ) *
      ((3 + P.γ) ^ 2 * (P.V * (P.V + P.B) * P.B / (3 * P.V + 4 * P.B) ^ 2)) := by
    unfold discNT
    ring
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hz, scaled_gap P hv hb hg hg',
    quadratic_interval _ _ _ _ ha, thetaNTlo, thetaNThi, hd,
    show 2 * (P.V + P.B) * (5 - P.γ) * P.γ = 2 * ((P.V + P.B) * (5 - P.γ) * P.γ) by ring]
