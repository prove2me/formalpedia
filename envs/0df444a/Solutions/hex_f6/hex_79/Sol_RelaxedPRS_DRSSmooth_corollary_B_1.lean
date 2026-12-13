-- Prove2me | solution 1 for RelaxedPRS.DRSSmooth.corollary_B_1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-13T15:33:35.163786+00:00
-- url     : https://prove2.me/submissions/b0f284eb-2412-4175-8626-dcc9784f8125

import Mathlib
import Definitions.hex_98.hex_41.Def_RelaxedPRS_DRSSmooth_Setting

open InnerProductSpace Filter
open scoped InnerProductSpace RealInnerProductSpace
open RelaxedPRS.DRSSmooth

set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Corollary B.1, p. 33, (B.2), the joint descent theorem. -/
theorem solution (f : H → EReal)
    (hf : ThreeOpSplitting.ConvexRates.IsProperClosedConvex f)
    (g : H → ℝ) (β : ℝ) (hβ : 0 < β)
    (hg : ThreeOpSplitting.ConvexRates.IsSmoothConvex β g) :
    ∀ x y w u : H, f x ≠ ⊤ → f y ≠ ⊤ →
      u ∈ MoreauProx.Characterization.subgrad f x →
      (f x).toReal + g x ≤ (f y).toReal + g y +
        inner ℝ (x - y) (gradient g w + u) +
        1 / (2 * β) * ‖w - x‖ ^ 2 := by
  have hβne : β ≠ 0 := ne_of_gt hβ
  -- Gradient inequality for the convex differentiable `g`.
  have hgradineq : ∀ a b : H, g a + inner ℝ (gradient g a) (b - a) ≤ g b := by
    intro a b
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => g (a + t • (b - a))) := by
      refine ⟨convex_univ, ?_⟩
      intro s _ t _ lam mu hlam hmu hsum
      have hmu' : mu = 1 - lam := by linarith
      subst hmu'
      have h := hg.1.2 (x := a + s • (b - a)) (Set.mem_univ _)
        (y := a + t • (b - a)) (Set.mem_univ _) hlam
        (show (0 : ℝ) ≤ 1 - lam by linarith) hsum
      simp only [smul_eq_mul]
      have harg : a + (lam * s + (1 - lam) * t) • (b - a)
          = lam • (a + s • (b - a)) + (1 - lam) • (a + t • (b - a)) := by
        module
      rw [harg]
      simpa [smul_eq_mul] using h
    have hderiv : HasDerivAt (fun t : ℝ => g (a + t • (b - a)))
        (inner ℝ (gradient g a) (b - a)) 0 := by
      have h1 : HasLineDerivAt ℝ g (fderiv ℝ g a (b - a)) a (b - a) :=
        (hg.2.1 a).hasFDerivAt.hasLineDerivAt (b - a)
      simpa [HasLineDerivAt] using h1
    have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (1 : ℝ)) zero_lt_one hderiv
    have hslope1 : slope (fun t : ℝ => g (a + t • (b - a))) 0 1 = g b - g a := by
      rw [slope_def_field]
      simp [add_sub_cancel]
    rw [hslope1] at hslope
    linarith
  -- Descent lemma for `g`.
  have hdescent : ∀ x w : H,
      g x ≤ g w + inner ℝ (gradient g w) (x - w) + 1 / (2 * β) * ‖x - w‖ ^ 2 := by
    intro x w
    set d : H := x - w with hd
    have hφderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => g (w + s • d)) (inner ℝ (gradient g (w + t • d)) d) t := by
      intro t
      have hline : HasDerivAt (fun s : ℝ => w + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add w
      have hgd : HasFDerivAt g (fderiv ℝ g (w + t • d)) (w + t • d) :=
        (hg.2.1 (w + t • d)).hasFDerivAt
      have hcomp := hgd.comp_hasDerivAt t hline
      have hfun : (g ∘ fun s : ℝ => w + s • d) = fun s : ℝ => g (w + s • d) := rfl
      rw [hfun] at hcomp
      simpa only [inner_gradient_left] using hcomp
    have hψderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => g (w + s • d) - s * inner ℝ (gradient g w) d -
            (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2)
          (inner ℝ (gradient g (w + t • d)) d - inner ℝ (gradient g w) d -
            (1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t)) t := by
      intro t
      have h1 := hφderiv t
      have h2 : HasDerivAt (fun s : ℝ => s * inner ℝ (gradient g w) d)
          (inner ℝ (gradient g w) d) t := by
        simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradient g w) d)
      have h3 : HasDerivAt (fun s : ℝ => (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2)
          ((1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t)) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        simpa using hp.const_mul ((1 / (2 * β)) * ‖d‖ ^ 2)
      exact (h1.sub h2).sub h3
    have hcont : ContinuousOn
        (fun s : ℝ => g (w + s • d) - s * inner ℝ (gradient g w) d -
          (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2) (Set.Icc (0 : ℝ) 1) := by
      apply ContinuousOn.sub
      · apply ContinuousOn.sub
        · exact (hg.2.1.continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
        · exact (continuous_id.mul continuous_const).continuousOn
      · exact (continuous_const.mul (continuous_id.pow 2)).continuousOn
    have hanti : AntitoneOn
        (fun s : ℝ => g (w + s • d) - s * inner ℝ (gradient g w) d -
          (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2) (Set.Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (D := Set.Icc (0 : ℝ) 1)
        (f' := fun t => inner ℝ (gradient g (w + t • d)) d - inner ℝ (gradient g w) d -
          (1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t)) (convex_Icc 0 1) hcont ?_ ?_
      · intro t _
        exact (hψderiv t).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨ht0, -⟩ := ht
        have hstep : inner ℝ (gradient g (w + t • d)) d - inner ℝ (gradient g w) d
            ≤ 1 / β * t * ‖d‖ ^ 2 := by
          rw [← inner_sub_left]
          calc inner ℝ (gradient g (w + t • d) - gradient g w) d
              ≤ ‖gradient g (w + t • d) - gradient g w‖ * ‖d‖ := real_inner_le_norm _ _
            _ ≤ (β⁻¹ * (t * ‖d‖)) * ‖d‖ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
                have hnorm : ‖t • d‖ = t * ‖d‖ := by
                  rw [norm_smul, Real.norm_of_nonneg ht0.le]
                simpa [hnorm] using hg.2.2 (w + t • d) w
            _ = 1 / β * t * ‖d‖ ^ 2 := by ring
        have hqval : (1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t) = 1 / β * t * ‖d‖ ^ 2 := by
          field_simp
        linarith
    have h10 := hanti (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩)
      (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl 1⟩) zero_le_one
    have h10' : g x - inner ℝ (gradient g w) (x - w) - 1 / (2 * β) * ‖x - w‖ ^ 2 ≤ g w := by
      simpa [hd, add_sub_cancel] using h10
    linarith
  -- Main argument.
  intro x y w u hfx hfy hu
  -- 1. Subgradient inequality at `y`.
  have hsub : (f x).toReal - (f y).toReal ≤ inner ℝ (x - y) u := by
    have hxbot : f x ≠ ⊥ := hu.1
    have hxtop : f x ≠ ⊤ := hu.2.1
    have hybot : f y ≠ ⊥ := hf.1 y
    have h := hu.2.2 y
    rw [← EReal.coe_toReal hxtop hxbot, ← EReal.coe_toReal hfy hybot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    have h2 : inner ℝ (y - x) u = -inner ℝ (x - y) u := by
      rw [show y - x = -(x - y) from (neg_sub x y).symm, inner_neg_left]
    rw [h2] at h
    linarith
  -- 2. Combine descent lemma and the gradient inequality.
  have hgd : g x - g y ≤ inner ℝ (gradient g w) (x - y) + 1 / (2 * β) * ‖x - w‖ ^ 2 := by
    have h1 := hdescent x w
    have h2 := hgradineq w y
    have h3 : inner ℝ (gradient g w) (x - w) - inner ℝ (gradient g w) (y - w)
        = inner ℝ (gradient g w) (x - y) := by
      rw [← inner_sub_right, show x - w - (y - w) = x - y by abel]
    linarith
  rw [inner_add_right, real_inner_comm (gradient g w) (x - y), norm_sub_rev w x]
  linarith
