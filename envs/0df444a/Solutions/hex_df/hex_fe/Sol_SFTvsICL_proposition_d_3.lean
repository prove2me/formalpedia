-- Prove2me | solution 1 for SFTvsICL.proposition_d_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:42:15.479718+00:00
-- url     : https://prove2.me/submissions/aa175aad-0051-4265-bfe9-a04541008007

import Mathlib
import Definitions.hex_f9.hex_df.Def_SFTvsICL_Homog

open SFTvsICL
open scoped NNReal

private lemma attained (f : ℝ≥0 → EReal) (n : ℝ) (hn : 0 ≤ n) (v : ℝ)
    (h : ∀ x, (v : EReal) ≤ f x ∧ (f x = v ↔ (x : ℝ) = n)) :
    (∀ x, (∀ y, f x ≤ f y) ↔ (x : ℝ) = n) ∧ (⨅ x, f x) = v := by
  have he := (h ⟨n, hn⟩).2.mpr rfl
  constructor
  · intro x
    rw [← (h x).2]
    exact ⟨fun hx => le_antisymm ((hx _).trans_eq he) (h x).1,
      fun hx y => hx.trans_le (h y).1⟩
  · exact le_antisymm ((iInf_le f _).trans_eq he) (le_iInf fun x => (h x).1)

private lemma reciprocalMin (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 < x) :
    2 * Real.sqrt (a * b) ≤ a / x + b * x ∧
    (a / x + b * x = 2 * Real.sqrt (a * b) ↔ x = Real.sqrt (a / b)) := by
  let u := Real.sqrt (a / b)
  have hsq : u ^ 2 = a / b := Real.sq_sqrt (by positivity)
  have ha' : u ^ 2 * b = a := (eq_div_iff hb.ne').mp hsq
  have he : Real.sqrt (a * b) = b * u := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold u; positivity)).mpr
    linear_combination -b * ha'
  rw [he]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hx]
    nlinarith only [ha', mul_nonneg hb.le (sq_nonneg (x - u))]
  · rw [← eq_sub_iff_add_eq, div_eq_iff hx.ne']
    change _ ↔ x = u
    constructor
    · intro h
      have : b * (x - u) ^ 2 = 0 := by linear_combination ha' + h
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hb.ne'))
    · rintro rfl
      linear_combination -ha'

private lemma shifted (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (k : ℝ) (hk : k = a / c ^ 2) (x : ℝ) (hx : 0 ≤ x) :
    let v := if k ≤ b then a / c else 2 * Real.sqrt (a * b) - b * c
    v ≤ a / (x + c) + b * x ∧
    (a / (x + c) + b * x = v ↔ x = max 0 (Real.sqrt (a / b) - c)) := by
  have hxc : 0 < x + c := by positivity
  have hs : Real.sqrt (a / b) ≤ c ↔ k ≤ b := by
    rw [Real.sqrt_le_iff, hk, div_le_iff₀ hb, div_le_iff₀ (by positivity : 0 < c ^ 2),
      mul_comm b, and_iff_right hc.le]
  dsimp only
  split_ifs with h
  · rw [max_eq_left (sub_nonpos.mpr (hs.mpr h))]
    have h' : a ≤ b * c ^ 2 := (div_le_iff₀ (by positivity : 0 < c ^ 2)).mp (hk ▸ h)
    rcases hx.eq_or_lt with h0|hpos
    · simp [← h0]
    · have hlt : a / c < a / (x + c) + b * x := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_left h' hx, show 0 < b * x ^ 2 * c by positivity]
      exact ⟨hlt.le, iff_of_false hlt.ne' hpos.ne'⟩
  · rw [max_eq_right (sub_nonneg.mpr (lt_of_not_ge (mt hs.mp h)).le), eq_sub_iff_add_eq]
    obtain ⟨hl, he⟩ := reciprocalMin a b (x+c) ha hb hxc
    constructor
    · linarith
    · rw [add_assoc, ← mul_add, he, eq_sub_iff_add_eq]

theorem solution (t : UserType) (ht : IsFeasibleType t) (RI RS : ℝ) (hRI : 0 < RI)
    (hRS : 0 < RS) (H : ℝ) (hH : 0 < H) :
    (∀ N : ℝ≥0, IsOptN t RI RS .SFT H N ↔
        (N : ℝ) = Real.sqrt (2 * t.sigt ^ 2 * t.d / (RS * H))) ∧
    (∀ N : ℝ≥0, IsOptN t RI RS .ICL H N ↔
        (N : ℝ) = max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r / (RI * H)) - 2 * t.sigt ^ 2 / t.zeta)) ∧
    Phi t RI RS .SFT H = ((2 * Real.sqrt (2 * t.sigt ^ 2 * t.d * RS * H) : ℝ) : EReal) ∧
    Phi t RI RS .ICL H =
      (((t.d - t.r) * t.tau +
        (if t.r * t.zeta ^ 2 / (2 * t.sigt ^ 2) ≤ RI * H then t.r * t.zeta
         else 2 * Real.sqrt (2 * t.r * t.sigt ^ 2 * RI * H) - RI * (2 * t.sigt ^ 2 / t.zeta) * H) : ℝ)
        : EReal) := by
  obtain ⟨hd, hr, _, _, hs, _, hp, htau⟩ := ht
  have hz : 0 < t.zeta := by unfold UserType.zeta; positivity
  have hsft := attained (cost42 t RI RS .SFT H)
      (Real.sqrt (2 * t.sigt ^ 2 * t.d / (RS * H))) (by positivity)
      (2 * Real.sqrt (2 * t.sigt ^ 2 * t.d * RS * H)) (by
    intro x
    by_cases hx : x = 0
    · have hpos : 0 < t.sigt ^ 2 * t.d := by positivity
      have hn : 0 < Real.sqrt (2 * t.sigt ^ 2 * t.d / (RS * H)) := by positivity
      simp [hx, cost42, err42, hpos, hn.ne, -EReal.coe_mul]
    · have hx' : 0 < (x : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hx)
      simp only [cost42, err42, if_neg hx, rates, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_eq_coe_iff, mul_assoc (2 * t.sigt ^ 2 * t.d) RS H, mul_right_comm RS (x : ℝ) H]
      exact reciprocalMin _ _ _ (by positivity) (by positivity) hx')
  refine ⟨hsft.1, ?_⟩
  let a := 2 * t.sigt ^ 2 * t.r
  let c := 2 * t.sigt ^ 2 / t.zeta
  let k := t.r * t.zeta ^ 2 / (2 * t.sigt ^ 2)
  have hk : k = a / c ^ 2 := by unfold k a c; field_simp
  have hac : a / c = t.r * t.zeta := by unfold a c; field_simp
  have hi := attained (cost42 t RI RS .ICL H)
      (max 0 (Real.sqrt (a / (RI * H)) - c)) (le_max_left _ _)
      ((t.d - t.r) * t.tau + (if k ≤ RI * H then a / c else 2 * Real.sqrt (a * (RI * H)) - RI * H * c)) (by
    intro x
    have h := shifted a (RI * H) c (by unfold a; positivity) (by positivity)
      (by unfold c; positivity) k hk x x.2
    simp only [cost42, err42, rates, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff,
      mul_right_comm RI (x : ℝ) H, add_comm (_ / _) ((t.d - t.r) * t.tau), add_assoc,
      add_le_add_iff_left, add_right_inj]
    exact h)
  refine ⟨hi.1, hsft.2, ?_⟩
  rw [hac, mul_right_comm RI H c, ← mul_assoc a, show a = 2 * t.r * t.sigt ^ 2 by unfold a; ring] at hi
  exact hi.2
