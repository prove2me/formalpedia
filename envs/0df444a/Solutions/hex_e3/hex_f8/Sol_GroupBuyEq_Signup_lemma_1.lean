-- Prove2me | solution 1 for GroupBuyEq.Signup.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:10.945293+00:00
-- url     : https://prove2.me/submissions/0310482e-11c3-41ed-999e-b59cc28237fb

import Mathlib
import Definitions.hex_7b.hex_44.Def_GroupBuyEq_Signup_Model

open GroupBuyEq.Signup

private lemma cutoff_zero (P : Params) (hd : 0 < P.d) (hδ : 0 ≤ P.δ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : V P a b (ubar P a b) = 0 := by
  unfold ubar
  split_ifs with h₁ h₂
  · have hbp : 0 < b := by
      by_contra! hn
      linarith only [hd, h₁.2, mul_nonpos_of_nonneg_of_nonpos hδ hn]
    have hlo := div_pos hd hbp
    have hhi := (div_le_iff₀ hbp).mpr h₁.2
    rw [show P.p0 - 2 * P.δ - P.d * (1 - 1 / b) =
        P.p0 - 2 * P.δ - P.d + P.d / b by ring]
    unfold V Params.p2 Params.p1
    rw [max_eq_right (by linarith only [hhi]), max_eq_left (by linarith only [hlo]),
        max_eq_right (by linarith only [hhi, hδ])]
    linear_combination div_mul_cancel₀ P.d hbp.ne'
  · have hsum : 0 < a + b := by
      by_contra! hn
      have az : a = 0 := by linarith
      have bz : b = 0 := by linarith
      have h := h₂.2
      rw [az, bz, mul_zero, mul_zero, add_zero] at h
      exact hd.not_ge h
    have hlo : -P.δ ≤ (P.d - P.δ * (a + 2 * b)) / (a + b) := by
      apply (le_div_iff₀ hsum).mpr
      linarith only [h₂.1]
    have hhi : (P.d - P.δ * (a + 2 * b)) / (a + b) ≤ 0 := by
      apply (div_le_iff₀ hsum).mpr
      linarith only [h₂.2]
    unfold V Params.p2 Params.p1
    rw [max_eq_left (by linarith only [hlo]), max_eq_left (by linarith only [hlo, hδ]),
        max_eq_right (by linarith only [hhi])]
    linear_combination div_mul_cancel₀ (P.d - P.δ * (a + 2 * b)) hsum.ne'
  · have hlow : P.δ * b < P.d := lt_of_not_ge fun h => h₁ ⟨hd.le, h⟩
    have hhigh : P.δ * a + 2 * P.δ * b < P.d := lt_of_not_ge fun h => h₂ ⟨hlow, h⟩
    unfold V Params.p2 Params.p1
    rw [max_eq_left (by linarith only [hhigh, hδ]), max_eq_left (by linarith only [hhigh, hδ]),
        max_eq_left (by linarith only [hhigh])]
    ring

private lemma strict_gain (P : Params) (hd : 0 < P.d) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ 1 - a - b) {x y : ℝ}
    (hx : 0 ≤ V P a b x) (hxy : x < y) : V P a b x < V P a b y := by
  have weak (p w : ℝ) (hw : 0 ≤ w) :
      w * max (x - p) (-P.d) ≤ w * max (y - p) (-P.d) :=
    mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hxy.le p) le_rfl) hw
  have strict (p w : ℝ) (hw : 0 ≤ w) (h : w * (-P.d) < w * max (x - p) (-P.d)) :
      w * max (x - p) (-P.d) < w * max (y - p) (-P.d) := by
    have hw' : 0 < w := lt_of_le_of_ne hw (by rintro rfl; simp at h)
    have hp : -P.d < x - p := by
      by_contra! hn
      rw [max_eq_right hn] at h
      exact lt_irrefl _ h
    rw [max_eq_left hp.le]
    exact mul_lt_mul_of_pos_left ((sub_lt_sub_right hxy p).trans_le (le_max_left _ _)) hw'
  unfold V at hx ⊢
  have active : a * (-P.d) < a * max (x - P.p1) (-P.d) ∨
      b * (-P.d) < b * max (x - P.p2) (-P.d) ∨
      (1 - a - b) * (-P.d) < (1 - a - b) * max (x - P.p0) (-P.d) := by
    by_contra! h
    linarith only [hx, hd, h.1, h.2.1, h.2.2]
  rcases active with h | h | h
  · linarith only [strict _ _ ha h, weak P.p2 _ hb, weak P.p0 _ hc]
  · linarith only [weak P.p1 _ ha, strict _ _ hb h, weak P.p0 _ hc]
  · linarith only [weak P.p1 _ ha, weak P.p2 _ hb, strict _ _ hc h]

theorem solution (P : Params) (hd : 0 < P.d) (hδ : 0 ≤ P.δ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (P.p2 ≤ ubar P a b ∧ ubar P a b ≤ P.p0) ∧ ∀ u : ℝ, 0 ≤ V P a b u ↔ ubar P a b ≤ u := by
  have hc : 0 ≤ 1 - a - b := by linarith
  have hz := cutoff_zero P hd hδ a b ha hb
  have gain {x y : ℝ} (hx : 0 ≤ V P a b x) (hxy : x < y) :=
    strict_gain P hd a b ha hb hc hx hxy
  have h21 : P.p2 ≤ P.p1 := sub_le_self _ hδ
  have h10 : P.p1 ≤ P.p0 := sub_le_self _ hδ
  have h2 : V P a b P.p2 ≤ 0 := by
    have term (p w : ℝ) (hw : 0 ≤ w) (hp : P.p2 ≤ p) :
        w * max (P.p2 - p) (-P.d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw (max_le (sub_nonpos.mpr hp) (neg_nonpos.mpr hd.le))
    exact add_nonpos (add_nonpos (term _ _ ha h21) (term _ _ hb le_rfl))
      (term _ _ hc (h21.trans h10))
  have h0 : 0 ≤ V P a b P.p0 := by
    have term (p w : ℝ) (hw : 0 ≤ w) (hp : p ≤ P.p0) :
        0 ≤ w * max (P.p0 - p) (-P.d) :=
      mul_nonneg hw ((sub_nonneg.mpr hp).trans (le_max_left _ _))
    exact add_nonneg (add_nonneg (term _ _ ha h10) (term _ _ hb (h21.trans h10)))
      (term _ _ hc le_rfl)
  refine ⟨⟨?_, ?_⟩, fun u => ⟨?_, ?_⟩⟩
  · exact le_of_not_gt fun h => (gain hz.ge h).not_ge (h2.trans hz.ge)
  · exact le_of_not_gt fun h => (gain h0 h).not_ge (hz.le.trans h0)
  · exact fun hu => le_of_not_gt fun h => (gain hu h).not_ge (hz.le.trans hu)
  · intro hu
    rcases hu.eq_or_lt with rfl | h
    · exact hz.ge
    · exact hz.ge.trans (gain hz.ge h).le
