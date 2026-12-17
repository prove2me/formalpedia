-- Prove2me | solution 1 for AdvanceSales.Pricing.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:47:34.724631+00:00
-- url     : https://prove2.me/submissions/56874e0b-dba4-4756-9940-486208f06fe8

import Mathlib
import Definitions.hex_9b.hex_2c.Def_AdvanceSales_Pricing_Setting

open Real Set AdvanceSales.Pricing

namespace Adv9SolB

noncomputable def g (x : ℝ) : ℝ := (1 - exp (-x)) / x

lemma phi_eq (x : ℝ) (hx : 0 < x) : phi x = g x := by
  unfold phi g; rw [if_neg hx.ne']

lemma g_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt g ((exp (-x) * (x + 1) - 1) / x ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - exp (-x)) (exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_sub 1
    exact this.congr_deriv (by ring)
  have := h1.div (hasDerivAt_id x) hx.ne'
  refine this.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma g_anti : StrictAntiOn g (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (g_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(g_deriv x hx).deriv]
    apply div_neg_of_neg_of_pos _ (by have : (0:ℝ) < x := hx; positivity)
    have h := add_one_lt_exp (show x ≠ 0 from (ne_of_gt hx))
    have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    have hpos := exp_pos (-x)
    nlinarith

lemma g_lt_one (x : ℝ) (hx : 0 < x) : g x < 1 := by
  unfold g
  rw [div_lt_one hx]
  have := add_one_le_exp (-x)
  have h2 : exp (-x) ≠ 1 - x := by
    intro h
    have := add_one_lt_exp (show -x ≠ 0 by linarith)
    linarith
  rcases lt_or_eq_of_le this with h | h
  · linarith
  · exact absurd h.symm (by intro h'; apply h2; linarith)

lemma g_ge_exp (x : ℝ) (hx : 0 < x) : exp (-x) ≤ g x := by
  unfold g
  rw [le_div_iff₀ hx]
  have := add_one_le_exp x
  have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-x)
  nlinarith

lemma g_le_inv (x : ℝ) (hx : 0 < x) : g x ≤ 1 / x := by
  unfold g
  apply div_le_div_of_nonneg_right _ hx.le
  have := exp_pos (-x); linarith

/-- The one-dimensional equilibrium condition with coefficient `A`. -/
def Cond (A x : ℝ) : Prop :=
  0 ≤ x ∧ (x = 0 → -1 + A * phi x ≤ 0) ∧ (0 < x → -1 + A * phi x = 0)

lemma cond_unique (A : ℝ) : ∃! x, Cond A x := by
  by_cases hA : A ≤ 1
  · refine ⟨0, ⟨le_refl 0, fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩, ?_⟩
    · simp [phi]; linarith
    · rintro x ⟨hx0, _, hx2⟩
      by_contra hne
      have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
      have h := hx2 hxpos
      rw [phi_eq x hxpos] at h
      have hg1 := g_lt_one x hxpos
      have hg0 : 0 < g x := lt_of_lt_of_le (exp_pos _) (g_ge_exp x hxpos)
      rcases le_or_gt A 0 with hA0 | hA0
      · nlinarith
      · nlinarith
  · push Not at hA
    -- existence via IVT on [x1, x2]
    set x1 := (A - 1) / (2 * A) with hx1
    have hApos : 0 < A := by linarith
    have hx1pos : 0 < x1 := div_pos (by linarith) (by linarith)
    have hx1lt : x1 < 1 := by rw [hx1, div_lt_one (by linarith)]; linarith
    set x2 := A + 1 with hx2
    have hg1 : 1 / A < g x1 := by
      have h1 := g_ge_exp x1 hx1pos
      have h2 := add_one_le_exp (-x1)
      have h3 : 1 / A < 1 - x1 := by
        rw [hx1]
        rw [div_lt_iff₀ hApos]
        field_simp
        nlinarith
      linarith
    have hg2 : g x2 < 1 / A := by
      have := g_le_inv x2 (by linarith)
      have h : 1 / x2 < 1 / A := by
        apply one_div_lt_one_div_of_lt hApos; linarith
      linarith
    have hcont : ContinuousOn g (Icc x1 x2) := by
      intro x hx
      exact (g_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hg2.le, hg1.le⟩
    have hxpos : 0 < x := by linarith [hx.1]
    refine ⟨x, ⟨hxpos.le, fun h => absurd h hxpos.ne', fun _ => ?_⟩, ?_⟩
    · rw [phi_eq x hxpos, hgx]; field_simp; ring
    · rintro y ⟨hy0, hy1, hy2⟩
      rcases eq_or_lt_of_le hy0 with h | hypos
      · exfalso
        have := hy1 h.symm
        rw [← h] at this
        simp [phi] at this
        linarith
      · have h := hy2 hypos
        rw [phi_eq y hypos] at h
        have hgy : g y = 1 / A := by field_simp; linarith
        exact g_anti.injOn hypos hxpos (by rw [hgy, hgx])

end Adv9SolB

open Adv9SolB in
theorem solution (v k : ℝ) (hk : 0 < k) :
    ∀ p : ℝ, 0 ≤ p → ∃! xy : ℝ × ℝ, IsEq v k p xy.1 xy.2 := by
  intro p _
  have key : ∀ x y : ℝ, IsEq v k p x y ↔ Cond (v - p - k) x ∧ Cond (exp (-x) * (v - p)) y := by
    intro x y
    unfold IsEq Cond u1 u2
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨h1, h3, h4⟩, ⟨h2, h5, h6⟩⟩
    · rintro ⟨⟨h1, h3, h4⟩, ⟨h2, h5, h6⟩⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨x, hx, hxu⟩ := cond_unique (v - p - k)
  obtain ⟨y, hy, hyu⟩ := cond_unique (exp (-x) * (v - p))
  refine ⟨(x, y), (key x y).2 ⟨hx, hy⟩, ?_⟩
  rintro ⟨x', y'⟩ h
  rw [key] at h
  have ex : x' = x := hxu x' h.1
  subst ex
  have ey : y' = y := hyu y' h.2
  subst ey
  rfl
