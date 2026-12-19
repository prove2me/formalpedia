-- Prove2me | solution 1 for AirrW2StarMonogamy.weighted_star_secular_law
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:02:02.056092+00:00
-- url     : https://prove2.me/submissions/5837e0b6-d7c6-4715-a011-015865692e24

import Mathlib
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy
set_option autoImplicit false

open Finset
open AirrW2StarMonogamy

namespace SM2Aux

lemma normSq_eq {k : ℕ} (v : Fin (k + 1) → ℝ) :
    normSq v = v 0 ^ 2 + ∑ j : Fin k, v j.succ ^ 2 := by
  unfold normSq; rw [Fin.sum_univ_succ]

lemma quad_scale {k : ℕ} (w : Fin k → ℝ) (v : Fin (k + 1) → ℝ) (c : ℝ) :
    starHalfLapQuad w (fun i => c * v i) = c ^ 2 * starHalfLapQuad w v := by
  unfold starHalfLapQuad
  have h : ∀ j : Fin k, w j * (c * v 0 - c * v j.succ) ^ 2 = c ^ 2 * (w j * (v 0 - v j.succ) ^ 2) := by
    intro j; ring
  simp only [h, ← Finset.mul_sum]
  ring

lemma normSq_scale {k : ℕ} (v : Fin (k + 1) → ℝ) (c : ℝ) :
    normSq (fun i => c * v i) = c ^ 2 * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma alg (lam w v0 v : ℝ) (h : lam - w / 2 ≠ 0) :
    (lam - w / 2) * (v + (w / 2) * v0 / (lam - w / 2)) ^ 2
      = (lam * v ^ 2 - (1 / 2) * (w * (v0 - v) ^ 2))
        + lam * (w / (2 * lam - w)) * v0 ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, lam = d + w / 2 := ⟨lam - w / 2, by ring⟩
  have hd : d ≠ 0 := by intro h0; apply h; rw [h0]; ring
  have e : 2 * (d + w / 2) - w = 2 * d := by ring
  have e2 : d + w / 2 - w / 2 = d := by ring
  rw [e, e2]
  field_simp
  ring

lemma upper {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (lam : ℝ)
    (hl : ∀ j, w j / 2 < lam) (hs : ∑ j : Fin k, w j / (2 * lam - w j) = 1)
    (v : Fin (k + 1) → ℝ) : starHalfLapQuad w v ≤ lam * normSq v := by
  have hd : ∀ j, 0 < lam - w j / 2 := fun j => by linarith [hl j]
  have hd2 : ∀ j, 0 < 2 * lam - w j := fun j => by linarith [hl j]
  have hterm : ∀ j : Fin k,
      (lam - w j / 2) * (v j.succ + (w j / 2) * v 0 / (lam - w j / 2)) ^ 2
        = (lam * v j.succ ^ 2 - (1 / 2) * (w j * (v 0 - v j.succ) ^ 2))
          + lam * (w j / (2 * lam - w j)) * v 0 ^ 2 := by
    intro j
    exact alg lam (w j) (v 0) (v j.succ) (hd j).ne'
  have hsum := Finset.sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun j _ => hterm j)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, hs] at hsum
  have hnn : 0 ≤ ∑ j : Fin k, (lam - w j / 2) * (v j.succ + (w j / 2) * v 0 / (lam - w j / 2)) ^ 2 :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
  rw [normSq_eq]
  unfold starHalfLapQuad
  nlinarith [hsum, hnn]

lemma attained {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (lam : ℝ)
    (hl : ∀ j, w j / 2 < lam) (hs : ∑ j : Fin k, w j / (2 * lam - w j) = 1) :
    ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ starHalfLapQuad w v = lam := by
  have hd : ∀ j, 0 < lam - w j / 2 := fun j => by linarith [hl j]
  let u : Fin (k + 1) → ℝ := Fin.cons 1 (fun j => -(w j / 2) / (lam - w j / 2))
  have hu0 : u 0 = 1 := rfl
  have hus : ∀ j : Fin k, u j.succ = -(w j / 2) / (lam - w j / 2) := fun j => rfl
  have hpos : 0 < normSq u := by
    rw [normSq_eq, hu0]
    have : 0 ≤ ∑ j : Fin k, u j.succ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    nlinarith
  have hupper := upper w hw lam hl hs u
  -- equality for u
  have heq : starHalfLapQuad w u = lam * normSq u := by
    have hd2 : ∀ j, 0 < 2 * lam - w j := fun j => by linarith [hl j]
    have hterm : ∀ j : Fin k,
        (lam - w j / 2) * (u j.succ + (w j / 2) * u 0 / (lam - w j / 2)) ^ 2 = 0 := by
      intro j
      rw [hus, hu0]
      have h1 := (hd j).ne'
      field_simp
      ring
    have hterm' : ∀ j : Fin k,
      (lam - w j / 2) * (u j.succ + (w j / 2) * u 0 / (lam - w j / 2)) ^ 2
        = (lam * u j.succ ^ 2 - (1 / 2) * (w j * (u 0 - u j.succ) ^ 2))
          + lam * (w j / (2 * lam - w j)) * u 0 ^ 2 := by
      intro j
      exact alg lam (w j) (u 0) (u j.succ) (hd j).ne'
    have hsum := Finset.sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun j _ => hterm' j)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, hs] at hsum
    have h0 : ∑ j : Fin k, (lam - w j / 2) * (u j.succ + (w j / 2) * u 0 / (lam - w j / 2)) ^ 2 = 0 :=
      Finset.sum_eq_zero (fun j _ => hterm j)
    rw [normSq_eq]
    unfold starHalfLapQuad
    nlinarith [hsum, h0]
  set s := Real.sqrt (normSq u) with hs'
  have hspos : 0 < s := Real.sqrt_pos.mpr hpos
  have hss : s ^ 2 = normSq u := Real.sq_sqrt hpos.le
  refine ⟨fun i => (1 / s) * u i, ?_, ?_⟩
  · rw [normSq_scale, ← hss]; field_simp
  · rw [quad_scale, heq, ← hss]; field_simp

lemma mono {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (a b : ℝ)
    (ha : ∀ j, w j / 2 < a) (hb : ∀ j, w j / 2 < b) (hab : a < b) :
    ∑ j : Fin k, w j / (2 * b - w j) < ∑ j : Fin k, w j / (2 * a - w j) := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne (fun j _ => ?_)
  have h1 : 0 < 2 * a - w j := by linarith [ha j]
  have h2 : 0 < 2 * b - w j := by linarith [hb j]
  exact div_lt_div_of_pos_left (hw j) h1 (by linarith)

lemma uniq {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) (a b : ℝ)
    (ha : ∀ j, w j / 2 < a) (hb : ∀ j, w j / 2 < b)
    (hsa : ∑ j : Fin k, w j / (2 * a - w j) = 1) (hsb : ∑ j : Fin k, w j / (2 * b - w j) = 1) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := mono hk w hw a b ha hb h; linarith
  · exact h
  · have := mono hk w hw b a hb ha h; linarith

lemma exists_root {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ lam : ℝ, (∀ j, w j / 2 < lam) ∧ ∑ j : Fin k, w j / (2 * lam - w j) = 1 := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ w hne
  set S := ∑ j : Fin k, w j with hS
  have hwi : w i ≤ S := Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i)
  have hwj : ∀ j, w j ≤ S := fun j => Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ j)
  let g : ℝ → ℝ := fun t => ∑ j : Fin k, w j / (2 * t - w j)
  have hcont : ContinuousOn g (Set.Icc (w i) S) := by
    refine continuousOn_finset_sum _ (fun j _ => ?_)
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun t ht => ?_)
    have := hi j (mem_univ j)
    have := ht.1
    have := hw i
    have := hw j
    linarith
  have hgl : 1 ≤ g (w i) := by
    have : w i / (2 * w i - w i) = 1 := by
      have := (hw i).ne'
      field_simp; ring
    calc (1:ℝ) = w i / (2 * w i - w i) := this.symm
      _ ≤ g (w i) := by
        refine Finset.single_le_sum (f := fun j => w j / (2 * w i - w j)) (fun j _ => ?_) (mem_univ i)
        have := hi j (mem_univ j)
        have := hw j
        have : 0 < 2 * w i - w j := by linarith [hw i]
        positivity
  have hgr : g S ≤ 1 := by
    have : ∀ j, w j / (2 * S - w j) ≤ w j / S := by
      intro j
      have hSpos : 0 < S := lt_of_lt_of_le (hw i) hwi
      have h1 : 0 < 2 * S - w j := by linarith [hwj j]
      exact div_le_div_of_nonneg_left (hw j).le hSpos (by linarith [hwj j])
    calc g S ≤ ∑ j : Fin k, w j / S := Finset.sum_le_sum (fun j _ => this j)
      _ = 1 := by
        rw [← Finset.sum_div]
        have hSpos : 0 < S := lt_of_lt_of_le (hw i) hwi
        exact div_self hSpos.ne'
  have hle : w i ≤ S := hwi
  obtain ⟨t, ht, htg⟩ := intermediate_value_Icc' hle hcont ⟨hgr, hgl⟩
  refine ⟨t, fun j => ?_, htg⟩
  have := hi j (mem_univ j)
  have := ht.1
  have := hw j
  linarith

theorem main (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) :
    (∀ j : Fin k, w j / 2 < lambdaStar w) ∧
    (∑ j : Fin k, w j / (2 * lambdaStar w - w j) = 1) ∧
    (∀ lam : ℝ, (∀ j, w j / 2 < lam) → (∑ j : Fin k, w j / (2 * lam - w j) = 1) → lam = lambdaStar w) := by
  obtain ⟨l0, hl0, hs0⟩ := exists_root hk w hw
  have hgreat : IsGreatest { r : ℝ | ∃ v : Fin (k + 1) → ℝ, normSq v = 1 ∧ r = starHalfLapQuad w v } l0 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨v, h1, h2⟩ := attained w hw l0 hl0 hs0
      exact ⟨v, h1, h2.symm⟩
    · rintro r ⟨v, h1, rfl⟩
      have := upper w hw l0 hl0 hs0 v
      rw [h1] at this; linarith
  have hL : lambdaStar w = l0 := hgreat.csSup_eq
  rw [hL]
  exact ⟨hl0, hs0, fun lam h1 h2 => uniq hk w hw lam l0 h1 hl0 h2 hs0⟩

end SM2Aux

theorem solution (k : ℕ) (hk : 1 ≤ k) (w : Fin k → ℝ) (hw : ∀ j, 0 < w j) :
    (∀ j : Fin k, w j / 2 < AirrW2StarMonogamy.lambdaStar w) ∧
    (∑ j : Fin k, w j / (2 * AirrW2StarMonogamy.lambdaStar w - w j) = 1) ∧
    (∀ lam : ℝ, (∀ j, w j / 2 < lam) → (∑ j : Fin k, w j / (2 * lam - w j) = 1) → lam = AirrW2StarMonogamy.lambdaStar w) :=
  SM2Aux.main k hk w hw
