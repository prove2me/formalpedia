-- Prove2me | solution 1 for AccelMM.BTMap.Supplement.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:20.219953+00:00
-- url     : https://prove2.me/submissions/837de375-a112-496a-bdc5-8b43f3641312

import Mathlib
import Definitions.hex_d1.hex_b6.Def_AccelMM_BTMap_Framework

open AccelMM
open AccelMM.BTMap

/-- Theorem 3.2, arXiv:1901.00150v3, p. 8: a local-domain MM step.
The MM output is unrestricted; the virtual gradient point belongs to `Xμ`. -/
theorem solution {n : ℕ} (f : E n → ℝ) (g : E n → E n → ℝ)
    (Xμ Xγ : Set (E n)) (μ γ δ : ℝ) (xstar x xnext : E n)
    (hμ : 0 < μ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf : ∀ u ∈ Xμ, DifferentiableAt ℝ f u)
    (hconv : ConvexOn ℝ Xμ f)
    (hsmooth : SmoothOn f Xμ μ)
    (hsub : Xγ ⊆ Xμ)
    (hPL : PLOn f Xγ γ xstar)
    (hxstar : xstar ∈ Xγ)
    (hmin : ∀ z, f xstar ≤ f z)
    (hmajorant : IsMajorant g f)
    (hgap : ∀ u ∈ Xμ, ∀ v ∈ Xμ,
      g u v - f u ≤ δ / 2 * ‖u - v‖ ^ 2)
    (hx : x ∈ Xγ)
    (hstep : ∀ z, g xnext x ≤ g z x)
    (hvirtual : x - (1 / (μ + δ)) • gradient f x ∈ Xμ) :
    f xnext - f xstar ≤ (1 - γ / (μ + δ)) * (f x - f xstar) := by
      set L := μ + δ with hL
      have hLpos : 0 < L := by positivity
      set G := gradient f x with hG
      set y := x - (1 / L) • G with hy
      have hxμ : x ∈ Xμ := hsub hx
      set d := y - x with hd
      have hdG : d = -((1 / L) • G) := by rw [hd, hy]; abel
      have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • d ∈ Xμ := fun t ht =>
        hconv.1.add_smul_sub_mem hxμ hvirtual ht
      -- derivative of f along the segment
      have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1,
          HasDerivAt (fun s : ℝ => f (x + s • d)) (inner ℝ (gradient f (x + t • d)) d) t := by
        intro t ht
        have h1 : HasDerivAt (fun s : ℝ => x + s • d) d t := by
          simpa using ((hasDerivAt_id t).smul_const d).const_add x
        have h2 := (hf _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t h1
        have h3 : (fderiv ℝ f (x + t • d)) d = inner ℝ (gradient f (x + t • d)) d := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        rw [← h3]; exact h2
      set φ : ℝ → ℝ := fun t => f (x + t • d) - t * inner ℝ G d - μ / 2 * t ^ 2 * ‖d‖ ^ 2 with hφ
      set φ' : ℝ → ℝ := fun t => inner ℝ (gradient f (x + t • d)) d - inner ℝ G d - μ * t * ‖d‖ ^ 2
        with hφ'
      have hφd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ (φ' t) t := by
        intro t ht
        have := ((hderiv t ht).sub ((hasDerivAt_id t).mul_const (inner ℝ G d))).sub
          (((hasDerivAt_pow 2 t).const_mul (μ / 2)).mul_const (‖d‖ ^ 2))
        refine this.congr_deriv ?_
        rw [hφ']; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have hφc : ContinuousOn φ (Set.Icc 0 1) := fun t ht =>
        (hφd t ht).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0:ℝ) < 1) hφc
        (fun t ht => hφd t (Set.Ioo_subset_Icc_self ht))
      have hcI : c ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hc
      have hφ'c : φ' c ≤ 0 := by
        have hlip := hsmooth _ (hseg c hcI) x hxμ
        have e : x + c • d - x = c • d := by abel
        rw [e, norm_smul, Real.norm_of_nonneg hc.1.le] at hlip
        have hin : inner ℝ (gradient f (x + c • d) - G) d ≤ ‖gradient f (x + c • d) - G‖ * ‖d‖ :=
          real_inner_le_norm _ _
        rw [inner_sub_left] at hin
        have : ‖gradient f (x + c • d) - G‖ * ‖d‖ ≤ μ * (c * ‖d‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        simp only [φ']
        nlinarith
      have hdesc : f y ≤ f x + inner ℝ G d + μ / 2 * ‖d‖ ^ 2 := by
        have h01 : φ 1 - φ 0 ≤ 0 := by
          have := hcd; rw [sub_zero, div_one] at this; linarith
        simp only [φ, one_smul, zero_smul, add_zero, one_pow, one_mul, zero_mul, zero_pow two_ne_zero,
          mul_zero, sub_zero] at h01
        have : x + d = y := by rw [hd]; abel
        rw [this] at h01
        linarith
      have hGd : inner ℝ G d = -(1 / L) * ‖G‖ ^ 2 := by
        rw [hdG, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
      have hdn : ‖d‖ ^ 2 = (1 / L) ^ 2 * ‖G‖ ^ 2 := by
        rw [hdG, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      have h1 : f xnext ≤ g xnext x := (hmajorant xnext x).1
      have h2 : g y x ≤ f y + δ / 2 * ‖y - x‖ ^ 2 := by
        have := hgap y hvirtual x hxμ; linarith
      have h3 := hstep y
      have hPLx := hPL x hx
      have key : f xnext ≤ f x - ‖G‖ ^ 2 / (2 * L) := by
        have : f xnext ≤ f x + inner ℝ G d + (μ / 2 + δ / 2) * ‖d‖ ^ 2 := by
          rw [← hd] at h2; linarith
        rw [hGd, hdn] at this
        have e : -(1 / L) * ‖G‖ ^ 2 + (μ / 2 + δ / 2) * ((1 / L) ^ 2 * ‖G‖ ^ 2)
            = -(‖G‖ ^ 2 / (2 * L)) := by
          rw [hL]; field_simp; ring
        linarith
      have hPL' : 2 * γ * (f x - f xstar) ≤ ‖G‖ ^ 2 := by
        have := hPLx; rw [← hG] at this
        have e : 1 / (2 * γ) * ‖G‖ ^ 2 = ‖G‖ ^ 2 / (2 * γ) := by ring
        rw [e, le_div_iff₀ (by positivity)] at this; linarith
      have e2 : (1 - γ / L) * (f x - f xstar) = (f x - f xstar) - 2 * γ * (f x - f xstar) / (2 * L) := by
        field_simp
      rw [e2]
      have : 2 * γ * (f x - f xstar) / (2 * L) ≤ ‖G‖ ^ 2 / (2 * L) :=
        div_le_div_of_nonneg_right hPL' (by positivity)
      linarith
