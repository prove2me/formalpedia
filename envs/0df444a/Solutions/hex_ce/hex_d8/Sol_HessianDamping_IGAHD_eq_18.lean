-- Prove2me | solution 1 for HessianDamping.IGAHD.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:48:35.404537+00:00
-- url     : https://prove2.me/submissions/c68a026f-eb8c-4027-a3ab-a7acf346f004

import Definitions.hex_36.hex_73.Def_HessianDamping_IGAHD_Setting
import Theorems.hex_ed.hex_aa.Thm_HessianDamping_IGAHD_lemma_1

open HessianDamping.IGAHD

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfdiff : Differentiable ℝ f)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (xstar : H) (hxstar : ∀ z : H, f xstar ≤ f z)
    (α β s : ℝ) (hα : 3 ≤ α) (hs : 0 < s) (hsL : s ≤ 1 / L)
    (hβ0 : 0 ≤ β) (hβs : β < 2 * Real.sqrt s)
    (x y : ℕ → H) (hrun : IsIGAHDRun f α β s x y)
    (k : ℕ) (hk : 1 ≤ k) (hkt : α - 1 ≤ (k : ℝ)) :
    tK α (k + 1) * (f (x (k + 1)) - f xstar) ≤
      (tK α (k + 1) - 1) * (f (x k) - f xstar)
      + inner ℝ (gradient f (y k)) ((tK α (k + 1) - 1) • (y k - x k) + y k - xstar)
      - s / 2 * tK α (k + 1) * ‖gradient f (y k)‖ ^ 2
      - s / 2 * (tK α (k + 1) - 1) * ‖gradient f (x k) - gradient f (y k)‖ ^ 2
      - s / 2 * ‖gradient f (y k)‖ ^ 2 := by
  have hden : 0 < α - 1 := by linarith only [hα]
  have hweight : 0 ≤ tK α (k + 1) - 1 := by
    apply sub_nonneg.mpr
    simpa only [tK, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      (one_le_div hden).mpr hkt
  have hgrad : gradient f xstar = 0 := by
    have hmin : IsLocalMin f xstar := Filter.Eventually.of_forall hxstar
    rw [gradient, hmin.fderiv_eq_zero, map_zero]
  have hstep := (hrun k hk).2
  have hdescent := lemma_1 f hfconv hfdiff L hL hLip s hs hsL
  have hcurrent := hdescent (x k) (y k)
  have hoptimal := hdescent xstar (y k)
  rw [← hstep] at hcurrent hoptimal
  simp only [hgrad, zero_sub, norm_neg] at hoptimal
  have hweighted := mul_le_mul_of_nonneg_left hcurrent hweight
  simp only [add_sub_assoc, inner_add_right, real_inner_smul_right]
  nlinarith only [hweighted, hoptimal]
