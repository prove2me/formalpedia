-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_quasi_arith_curvature
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:03:57.242703+00:00
-- url     : https://prove2.me/submissions/bdcec64c-8718-422c-89dd-6020b84c69b9

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ad.hex_d6.Thm_PriorAgnosticAgg_Reg01_antidiag_curvature

universe u

namespace PriorAgnosticAgg

namespace QACurv01

/-- First-order Taylor bound extracted from `HasDerivAt`. -/
lemma lo_bound {g : ℝ → ℝ} {d a : ℝ} (h : HasDerivAt g d a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t, |t| < δ → |g (a + t) - g a - d * t| ≤ η * |t| := by
  have h1 := h.isLittleO
  rw [Asymptotics.isLittleO_iff] at h1
  have h2 := h1 hη
  rw [Metric.eventually_nhds_iff] at h2
  obtain ⟨δ, hδ, H⟩ := h2
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h3 := H (y := a + t) (by rw [Real.dist_eq]; simpa using ht)
  have e : a + t - a = t := by ring
  simp only [e, Real.norm_eq_abs, smul_eq_mul] at h3
  rw [mul_comm d t]; exact h3

/-- Second symmetric difference bound at `1/2`. -/
lemma second_diff {g dg : ℝ → ℝ} {g2 : ℝ} (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (dg x) x)
    (hdg : HasDerivAt dg g2 (1 / 2)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ ε, 0 < ε → ε < δ →
      (g2 - η) * ε ^ 2 ≤ g (1 / 2 + ε) + g (1 / 2 - ε) - 2 * g (1 / 2) ∧
      g (1 / 2 + ε) + g (1 / 2 - ε) - 2 * g (1 / 2) ≤ (g2 + η) * ε ^ 2 := by
  obtain ⟨δ0, hδ0, H⟩ := lo_bound hdg hη
  refine ⟨min δ0 (1 / 4), lt_min hδ0 (by norm_num), min_le_right _ _, fun ε hε hεδ => ?_⟩
  have hεδ0 : ε < δ0 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε4 : ε < 1 / 4 := lt_of_lt_of_le hεδ (min_le_right _ _)
  set φ : ℝ → ℝ := fun t => g (1 / 2 + t) + g (1 / 2 - t) - 2 * g (1 / 2) with hφ
  have hd : ∀ t ∈ Set.Icc (0:ℝ) ε, HasDerivAt φ (dg (1 / 2 + t) - dg (1 / 2 - t)) t := by
    intro t ht
    have m1 : 1 / 2 + t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have m2 : 1 / 2 - t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have d1 := (hg _ m1).comp t ((hasDerivAt_id t).const_add (1 / 2))
    have d2 := (hg _ m2).comp t ((hasDerivAt_id t).const_sub (1 / 2))
    have := (d1.add d2).sub_const (2 * g (1 / 2))
    exact this.congr_deriv (by ring)
  -- derivative bounds on (0, ε)
  have hD : ∀ t ∈ Set.Icc (0:ℝ) ε,
      2 * (g2 - η) * t ≤ dg (1 / 2 + t) - dg (1 / 2 - t) ∧
      dg (1 / 2 + t) - dg (1 / 2 - t) ≤ 2 * (g2 + η) * t := by
    intro t ht
    have t0 := ht.1
    have h1 := H t (by rw [abs_of_nonneg t0]; linarith [ht.2])
    have h2 := H (-t) (by rw [abs_neg, abs_of_nonneg t0]; linarith [ht.2])
    rw [abs_of_nonneg t0] at h1
    rw [abs_neg, abs_of_nonneg t0, ← sub_eq_add_neg] at h2
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  have hcont : ∀ c : ℝ, ContinuousOn (fun t => φ t - c * t ^ 2) (Set.Icc (0:ℝ) ε) := by
    intro c t ht
    exact ((hd t ht).continuousAt.sub (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt
  have hderc : ∀ c : ℝ, ∀ t ∈ interior (Set.Icc (0:ℝ) ε),
      HasDerivWithinAt (fun t => φ t - c * t ^ 2)
        (dg (1 / 2 + t) - dg (1 / 2 - t) - c * (2 * t)) (interior (Set.Icc (0:ℝ) ε)) t := by
    intro c t ht
    have ht' := interior_subset ht
    have := (hd t ht').sub ((hasDerivAt_pow 2 t).const_mul c)
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have φ0 : φ 0 = 0 := by simp [hφ]; ring
  constructor
  · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε) (hcont (g2 - η)) (hderc (g2 - η))
      (by
        intro t ht
        have := (hD t (interior_subset ht)).1
        linarith)
    have := hm ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε.le
    simp only [φ0] at this
    have e : φ ε = g (1 / 2 + ε) + g (1 / 2 - ε) - 2 * g (1 / 2) := rfl
    nlinarith
  · -- here the function is antitone; use the negated version
    have hm2 : ∀ t ∈ Set.Icc (0:ℝ) ε, φ t - (g2 + η) * t ^ 2 ≤ φ 0 - (g2 + η) * 0 ^ 2 := by
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 ε) (hcont (g2 + η)) (hderc (g2 + η))
        (by
          intro t ht
          have := (hD t (interior_subset ht)).2
          linarith)
      intro t ht
      exact hanti ⟨le_rfl, hε.le⟩ ht ht.1
    have := hm2 ε ⟨hε.le, le_rfl⟩
    simp only [φ0] at this
    have e : φ ε = g (1 / 2 + ε) + g (1 / 2 - ε) - 2 * g (1 / 2) := rfl
    nlinarith

end QACurv01

/-- **Curvature criterion for symmetric quasi-arithmetic means.** If `f` is the quasi-arithmetic mean
with generator `g` (i.e. `g(f(x₁,x₂)) = (g x₁ + g x₂)/2`), `f` is symmetric and the identity on the
diagonal, `g` is differentiable on `(0,1)` with derivative `g'` that is differentiable at `1/2`, and
`f` attains the minimax value `1/4` over structures with states `{0,1}`, then `|g''(1/2)| ≤ 6 |g'(1/2)|`. -/
theorem Reg01_quasi_arith_curvature_aux (g dg : ℝ → ℝ) (g2 : ℝ)
    (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (dg x) x) (hdg : HasDerivAt dg g2 (1 / 2))
    (f : ℝ → ℝ → ℝ) (hdiag : ∀ x ∈ Set.Icc (0:ℝ) 1, f x x = x) (hsym : ∀ x y, f x y = f y x)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = (g x₁ + g x₂) / 2)
    (hR : Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((1 / 4 : ℝ) : EReal)) :
    |g2| ≤ 6 * |dg (1 / 2)| := by
  by_contra hc
  push Not at hc
  set D := |dg (1 / 2)| with hD
  set η := (|g2| - 6 * D) / 8 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨δ1, hδ1, hδ14, H1⟩ := QACurv01.second_diff hg hdg hη0
  obtain ⟨δ2, hδ2, H2⟩ := QACurv01.lo_bound (hg (1 / 2) ⟨by norm_num, by norm_num⟩) hη0
  set ε := min (δ1 / 2) (min (1 / 6) δ2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by norm_num) hδ2)
  have hε1 : ε < δ1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε6 : ε ≤ 1 / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε2 : ε ≤ δ2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hcurv := Reg01_antidiag_curvature.{u} f hdiag hsym hR ε (by rw [abs_of_pos hε0]; exact hε6)
  set m := f (1 / 2 - ε) (1 / 2 + ε) with hm
  have hsmall : |m - 1 / 2| < δ2 := by
    have : 3 * ε ^ 2 < δ2 := by nlinarith
    linarith
  have hT := H2 (m - 1 / 2) hsmall
  rw [show (1 / 2 : ℝ) + (m - 1 / 2) = m by ring] at hT
  have hgm := hfg (1 / 2 - ε) ⟨by linarith, by linarith⟩ (1 / 2 + ε) ⟨by linarith, by linarith⟩
  rw [← hm] at hgm
  obtain ⟨S1, S2⟩ := H1 ε hε0 hε1
  -- |g m - g(1/2)| ≤ (D + η) * 3 ε²
  have hdm : |dg (1 / 2) * (m - 1 / 2)| ≤ D * (3 * ε ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcurv (abs_nonneg _)
  have hηm : η * |m - 1 / 2| ≤ η * (3 * ε ^ 2) := mul_le_mul_of_nonneg_left hcurv hη0.le
  have hG : |g m - g (1 / 2)| ≤ (D + η) * (3 * ε ^ 2) := by
    have := abs_sub_abs_le_abs_sub (g m - g (1 / 2)) (dg (1 / 2) * (m - 1 / 2))
    have e : g m - g (1 / 2) - dg (1 / 2) * (m - 1 / 2) = g m - g (1 / 2) - dg (1 / 2) * (m - 1 / 2) := rfl
    nlinarith [abs_nonneg (dg (1 / 2) * (m - 1 / 2))]
  have hphi : g (1 / 2 + ε) + g (1 / 2 - ε) - 2 * g (1 / 2) = 2 * (g m - g (1 / 2)) := by
    rw [hgm]; ring
  have hab := abs_le.1 hG
  have he2 : 0 < ε ^ 2 := by positivity
  have k1 : (g2 - η) * ε ^ 2 ≤ (6 * (D + η)) * ε ^ 2 := by nlinarith
  have k2 : (-(g2 + η)) * ε ^ 2 ≤ (6 * (D + η)) * ε ^ 2 := by nlinarith
  have l1 := le_of_mul_le_mul_right k1 he2
  have l2 := le_of_mul_le_mul_right k2 he2
  rcases abs_cases g2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hη <;> linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (g dg : ℝ → ℝ) (g2 : ℝ)
    (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g (dg x) x) (hdg : HasDerivAt dg g2 (1 / 2))
    (f : ℝ → ℝ → ℝ) (hdiag : ∀ x ∈ Set.Icc (0:ℝ) 1, f x x = x) (hsym : ∀ x y, f x y = f y x)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = (g x₁ + g x₂) / 2)
    (hR : Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((1 / 4 : ℝ) : EReal)) :
    |g2| ≤ 6 * |dg (1 / 2)| :=
  Reg01_quasi_arith_curvature_aux.{u} g dg g2 hg hdg f hdiag hsym hfg hR
