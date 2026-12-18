-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.ratRound_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:40.141521+00:00
-- url     : https://prove2.me/submissions/49a197cf-7ee8-4dac-a292-f0d3e8ea5b02

import Mathlib
import Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound

namespace ProperEqExtensive.PPADRedRR

open ProperEqExtensive.PPADRed

lemma rr_inv_den_lt (r : ℚ) (h : Int.fract r ≠ 0) : ((Int.fract r)⁻¹).den < r.den := by
  rw [Rat.den_inv_of_ne_zero h]
  have h0 : 0 < Int.fract r := lt_of_le_of_ne (Int.fract_nonneg r) (Ne.symm h)
  have h1 : Int.fract r < 1 := Int.fract_lt_one r
  have hlt := Rat.num_lt_denom_iff.mpr h1
  have hpos : 0 < (Int.fract r).num := Rat.num_pos.mpr h0
  rw [Rat.den_intFract] at hlt
  omega

lemma rr_mem (f : ℕ) : ∀ (r : ℚ), r.den ≤ f + 1 → ∀ n, ((r : ℝ).convergent n) ∈ qconvs f r := by
  induction f with
  | zero =>
    intro r hr n
    have hd : r.den = 1 := by have := r.den_pos; omega
    have hr' : r = (r.num : ℚ) := (Rat.den_eq_one_iff r).mp hd |>.symm
    have hc : (r : ℝ) = ((r.num : ℤ) : ℝ) := by rw [hr']; push_cast; simp
    rw [hc, Real.convergent_of_int]
    simp only [qconvs, List.mem_singleton]
    conv_rhs => rw [hr']
    simp
  | succ f ih =>
    intro r hr n
    by_cases hfr : Int.fract r = 0
    · have hr' : r = (⌊r⌋ : ℚ) := by
        have := Int.floor_add_fract r
        rw [hfr, add_zero] at this
        exact this.symm
      have hc : (r : ℝ) = ((⌊r⌋ : ℤ) : ℝ) := by
        conv_lhs => rw [hr']
        push_cast; rfl
      rw [hc, Real.convergent_of_int]
      simp [qconvs, hfr]
    · simp only [qconvs, hfr, if_false, List.mem_cons, List.mem_map]
      cases n with
      | zero =>
        left
        rw [Real.convergent_zero, Rat.floor_cast]
      | succ n =>
        right
        have hd := rr_inv_den_lt r hfr
        refine ⟨((((Int.fract r)⁻¹ : ℚ) : ℝ).convergent n), ih _ (by omega) n, ?_⟩
        rw [Real.convergent_succ, Rat.floor_cast, ← Rat.cast_fract, ← Rat.cast_inv]

lemma rr_closest_aux (r : ℚ) : ∀ (cs : List ℚ) (c : ℚ),
    (cs.foldl (fun best d => if |d - r| < |best - r| then d else best) c ∈ c :: cs) ∧
    ∀ d ∈ c :: cs, |cs.foldl (fun best d => if |d - r| < |best - r| then d else best) c - r| ≤ |d - r| := by
  intro cs
  induction cs with
  | nil => intro c; simp
  | cons e es ih =>
    intro c
    simp only [List.foldl_cons]
    by_cases he : |e - r| < |c - r|
    · rw [if_pos he]
      obtain ⟨h1, h2⟩ := ih e
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons] at h1 ⊢; tauto
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd
        · exact le_trans (h2 e (by simp)) he.le
        · exact h2 _ (by simp)
        · exact h2 d (by simp [hd])
    · rw [if_neg he]
      obtain ⟨h1, h2⟩ := ih c
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons] at h1 ⊢; tauto
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd
        · exact h2 _ (by simp)
        · exact le_trans (h2 c (by simp)) (not_lt.mp he)
        · exact h2 d (by simp [hd])

lemma rr_closest (r : ℚ) (l : List ℚ) (hl : l ≠ []) :
    closestTo r l ∈ l ∧ ∀ d ∈ l, |closestTo r l - r| ≤ |d - r| := by
  cases l with
  | nil => exact absurd rfl hl
  | cons c cs => exact rr_closest_aux r cs c

lemma rr_unique (a b : ℚ) (H : ℕ) (ha : a.den ≤ H) (hb : b.den ≤ H) (r : ℝ)
    (hra : |(a : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) (hrb : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) :
    a = b := by
  by_contra hne
  have hH : (0 : ℝ) < H := by
    have := a.den_pos
    exact_mod_cast lt_of_lt_of_le this ha
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hden : ((a - b).den : ℝ) ≤ (a.den : ℝ) * b.den := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.sub_den_dvd a b)
  have hge : (1 : ℝ) / ((a - b).den : ℝ) ≤ |((a - b : ℚ) : ℝ)| := by
    have hn : 1 ≤ |(a - b).num| := Int.one_le_abs (Rat.num_ne_zero.mpr hsub)
    have hdpos : (0 : ℝ) < (a - b).den := by exact_mod_cast (a - b).den_pos
    rw [div_le_iff₀ hdpos]
    have : ((a - b : ℚ) : ℝ) * (a - b).den = (a - b).num := by
      have h := Rat.mul_den_eq_num (a - b)
      exact_mod_cast h
    rw [← abs_of_pos hdpos, ← abs_mul, this]
    exact_mod_cast hn
  have hdH : (a.den : ℝ) * b.den ≤ (H : ℝ) ^ 2 := by
    have h1 : (a.den : ℝ) ≤ H := by exact_mod_cast ha
    have h2 : (b.den : ℝ) ≤ H := by exact_mod_cast hb
    rw [sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hdpos : (0 : ℝ) < (a - b).den := by exact_mod_cast (a - b).den_pos
  have hlow : 1 / (H : ℝ) ^ 2 ≤ |((a - b : ℚ) : ℝ)| := by
    refine le_trans ?_ hge
    apply one_div_le_one_div_of_le hdpos
    linarith
  have htri : |((a - b : ℚ) : ℝ)| < 1 / (H : ℝ) ^ 2 := by
    have : ((a - b : ℚ) : ℝ) = ((a : ℝ) - r) - ((b : ℝ) - r) := by push_cast; ring
    rw [this]
    calc |((a : ℝ) - r) - ((b : ℝ) - r)| ≤ |(a : ℝ) - r| + |(b : ℝ) - r| := abs_sub _ _
      _ < 1 / (2 * (H : ℝ) ^ 2) + 1 / (2 * (H : ℝ) ^ 2) := add_lt_add hra hrb
      _ = 1 / (H : ℝ) ^ 2 := by field_simp; ring
  linarith

theorem rr_spec (r : ℚ) (H : ℕ) (b : ℚ) (hb : b.den ≤ H)
    (hbr : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) : ratRound r H = b := by
  have hbpos : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hleg : |(r : ℝ) - b| < 1 / (2 * (b.den : ℝ) ^ 2) := by
    rw [abs_sub_comm]
    refine lt_of_lt_of_le hbr ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (b.den : ℝ) ≤ H := by exact_mod_cast hb
    nlinarith
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hleg
  have hmem : b ∈ qconvs r.den r := by
    rw [hn]; exact rr_mem r.den r (by omega) n
  set l := (qconvs r.den r).filter (fun c => decide (c.den ≤ H)) with hl
  have hbl : b ∈ l := by
    rw [hl, List.mem_filter]; exact ⟨hmem, by simpa using hb⟩
  have hne : l ≠ [] := List.ne_nil_of_mem hbl
  obtain ⟨h1, h2⟩ := rr_closest r l hne
  have hcden : (closestTo r l).den ≤ H := by
    rw [hl, List.mem_filter] at h1; simpa using h1.2
  have hcl : |((closestTo r l : ℚ) : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2) := by
    have := h2 b hbl
    have hc : |((closestTo r l : ℚ) : ℝ) - (r : ℝ)| = ((|closestTo r l - r| : ℚ) : ℝ) := by push_cast; rfl
    have hb' : |((b : ℚ) : ℝ) - (r : ℝ)| = ((|b - r| : ℚ) : ℝ) := by push_cast; rfl
    rw [hc]
    rw [hb'] at hbr
    exact lt_of_le_of_lt (by exact_mod_cast this) hbr
  exact rr_unique _ _ H hcden hb r hcl hbr

end ProperEqExtensive.PPADRedRR

open ProperEqExtensive.PPADRed ProperEqExtensive.PPADRedRR in
theorem solution (r : ℚ) (H : ℕ) (b : ℚ) (hb : b.den ≤ H) (hbr : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) : ratRound r H = b :=
  rr_spec r H b hb hbr
