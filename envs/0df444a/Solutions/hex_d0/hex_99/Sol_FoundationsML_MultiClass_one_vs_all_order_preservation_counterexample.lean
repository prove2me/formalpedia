-- Prove2me | solution 1 for FoundationsML.MultiClass.one_vs_all_order_preservation_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:47:11.563298+00:00
-- url     : https://prove2.me/submissions/31b00fe2-651a-4346-9d7e-adc0955d2b3a

import Mathlib

open Finset Real

theorem solution :
    let φ : ℝ → ℝ := fun x => Real.exp (-x) + x
    (ConvexOn ℝ Set.univ φ ∧ Differentiable ℝ φ ∧ BddBelow (Set.range φ) ∧
      (∀ z : ℝ, 0 < z → φ z < φ (-z)) ∧ deriv φ 0 = 0) ∧
    ∀ (K : ℕ) (q : Fin K → ℝ), (∀ c, 0 ≤ q c) → ∑ c, q c = 1 →
      let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, (q c * φ (f c) + (1 - q c) * φ (-f c))
      (∀ g, W 0 ≤ W g) ∧ (∀ f, (∀ g, W f ≤ W g) → f = 0) ∧
      (∀ i j : Fin K, q i < q j → ∀ f, (∀ g, W f ≤ W g) → f i = f j) ∧
      (∀ i : Fin K, ∃ f : Fin K → ℝ, (∀ k, f k ≤ f i) ∧ ∀ g, W f ≤ W g) := by
  intro φ
  have hconv : ConvexOn ℝ Set.univ φ := by
    have h1 : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      simp only [smul_eq_mul] at this ⊢
      convert this using 2; ring
    exact h1.add (convexOn_id convex_univ)
  have hderiv : ∀ x, HasDerivAt φ (-Real.exp (-x) + 1) x := by
    intro x
    have := ((hasDerivAt_neg x).exp).fun_add (hasDerivAt_id' x)
    simpa [φ] using this
  have hdiff : Differentiable ℝ φ := fun x => (hderiv x).differentiableAt
  -- key pointwise inequality: V(q,x) - V(q,0) ≥ 0, strict if x ≠ 0
  have hV : ∀ (r x : ℝ), 0 ≤ r → r ≤ 1 →
      r * φ 0 + (1 - r) * φ (-0) ≤ r * φ x + (1 - r) * φ (-x) := by
    intro r x h0 h1
    simp only [φ, neg_zero, Real.exp_zero, add_zero, neg_neg]
    have e1 := Real.add_one_le_exp (-x)
    have e2 := Real.add_one_le_exp x
    nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ Real.exp (-x) - (-x + 1)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (by linarith : (0:ℝ) ≤ Real.exp x - (x + 1))]
  have hVs : ∀ (r x : ℝ), 0 ≤ r → r ≤ 1 → x ≠ 0 →
      r * φ 0 + (1 - r) * φ (-0) < r * φ x + (1 - r) * φ (-x) := by
    intro r x h0 h1 hx
    simp only [φ, neg_zero, Real.exp_zero, add_zero, neg_neg]
    have e1 := Real.add_one_lt_exp (neg_ne_zero.2 hx)
    have e2 := Real.add_one_lt_exp hx
    rcases (show r = 0 ∨ 0 < r from h0.eq_or_lt.imp Eq.symm id) with hr | hr
    · subst hr; nlinarith
    · nlinarith [mul_pos hr (by linarith : (0:ℝ) < Real.exp (-x) - (-x + 1)),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - r) (by linarith : (0:ℝ) ≤ Real.exp x - (x + 1))]
  refine ⟨⟨hconv, hdiff, ⟨1, ?_⟩, fun z hz => ?_, ?_⟩, fun K q hq0 hq1 => ?_⟩
  · rintro _ ⟨x, rfl⟩
    have := Real.add_one_le_exp (-x)
    simp only [φ]; linarith
  · simp only [φ, neg_neg]
    have := Real.sinh_lt_cosh z
    have hs : z < Real.sinh z := by
      have := Real.self_lt_sinh_iff.2 hz; exact this
    rw [Real.sinh_eq] at hs
    linarith
  · rw [(hderiv 0).deriv]; simp
  intro W
  have hq1' : ∀ c, q c ≤ 1 := by
    intro c
    have := single_le_sum (f := q) (fun k _ => hq0 k) (mem_univ c)
    linarith
  have hmin0 : ∀ g, W 0 ≤ W g := by
    intro g
    exact sum_le_sum fun c _ => by simpa using hV (q c) (g c) (hq0 c) (hq1' c)
  have huniq : ∀ f, (∀ g, W f ≤ W g) → f = 0 := by
    intro f hf
    by_contra hne
    obtain ⟨c, hc⟩ : ∃ c, f c ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hlt : W 0 < W f := by
      refine sum_lt_sum (fun c _ => by simpa using hV (q c) (f c) (hq0 c) (hq1' c))
        ⟨c, mem_univ c, by simpa using hVs (q c) (f c) (hq0 c) (hq1' c) hc⟩
    linarith [hf 0]
  refine ⟨hmin0, huniq, fun i j _ f hf => ?_, fun i => ⟨0, fun k => le_refl _, hmin0⟩⟩
  rw [huniq f hf]; rfl
