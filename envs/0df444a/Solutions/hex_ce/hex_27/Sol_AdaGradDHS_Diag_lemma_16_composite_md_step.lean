-- Prove2me | solution 1 for AdaGradDHS.Diag.lemma_16_composite_md_step
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:06.5293+00:00
-- url     : https://prove2.me/submissions/3b2f43e8-be8a-4a58-a831-d411d7a4460c

import Mathlib
import Definitions.hex_42.hex_41.Def_AdaGradDHS_Diag_bregman
import Definitions.hex_c4.hex_65.Def_AdaGradDHS_Diag_IsOneStronglyConvexWrt
import Definitions.hex_f3.hex_01.Def_AdaGradDHS_Diag_IsDualBound

open AdaGradDHS.Diag

private lemma segment_derivative_nonneg {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hd : DifferentiableAt ℝ ψ x)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ x ≤ ψ (AffineMap.lineMap x y t) + t * c) :
    0 ≤ inner ℝ (gradient ψ x) (y - x) + c := by
  have hm : IsMinOn (fun t : ℝ => ψ (AffineMap.lineMap x y t) + t * c) (Set.Icc 0 1) 0 := by
    refine isMinOn_iff.mpr fun t ht => ?_
    simpa only [AffineMap.lineMap_apply_zero, zero_mul, add_zero] using h t ht
  have hl : HasDerivAt (AffineMap.lineMap x y) (y - x) (0 : ℝ) :=
    AffineMap.hasDerivAt_lineMap
  have hψ := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hder := hψ.add ((hasDerivAt_id' (0 : ℝ)).mul_const c)
  have ht : (1 : ℝ) - 0 ∈ posTangentConeAt (Set.Icc 0 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc zero_le_one])
  rw [inner_gradient_left]
  simpa using hm.localize.hasFDerivWithinAt_nonneg hder.hasFDerivAt.hasFDerivWithinAt ht

theorem solution {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ConvexOn ℝ X φ) {η : ℝ} (hη : 0 < η) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hsc : IsOneStronglyConvexWrt X ψ n)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g xt xnext xstar : EuclideanSpace ℝ (Fin d)} (hxt : xt ∈ X) (hxnext : xnext ∈ X)
    (hmin : ∀ y ∈ X, η * inner ℝ g xnext + η * φ xnext + bregman ψ xnext xt ≤
      η * inner ℝ g y + η * φ y + bregman ψ y xt)
    (hsub : f xt + inner ℝ g (xstar - xt) ≤ f xstar) (hxstar : xstar ∈ X)
    {G : ℝ} (hG : IsDualBound n g G) :
    η * (f xt - f xstar) + η * (φ xnext - φ xstar) ≤
      bregman ψ xstar xt - bregman ψ xstar xnext + η ^ 2 / 2 * G ^ 2 := by
  -- Bound the nonsmooth term by its chord, then differentiate along the segment.
  have hopt : 0 ≤ inner ℝ (gradient ψ xnext) (xstar - xnext) +
      (η * inner ℝ g (xstar - xnext) + η * (φ xstar - φ xnext) -
        inner ℝ (gradient ψ xt) (xstar - xnext)) := by
    apply segment_derivative_nonneg (hsc.1 xnext hxnext)
    intro t ht
    have hm := hmin _ (hφ.1.lineMap_mem hxnext hxstar ht)
    have hc := hφ.2 hxnext hxstar (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [AffineMap.lineMap_apply_module, bregman, inner_sub_right, inner_add_right,
      real_inner_smul_right, smul_eq_mul] at hm hc ⊢
    linarith only [hm, mul_le_mul_of_nonneg_left hc hη.le]
  -- Expand the three Bregman terms and complete the square for the step length.
  have hf := mul_le_mul_of_nonneg_left hsub hη.le
  have hg := mul_le_mul_of_nonneg_left (hG (xt - xnext)) hη.le
  have hstrong := hsc.2 xt hxt xnext hxnext
  simp only [bregman, inner_sub_right] at hf hg hopt hstrong ⊢
  linarith only [hf, hg, hopt, hstrong, sq_nonneg (η * G - n (xt - xnext))]
