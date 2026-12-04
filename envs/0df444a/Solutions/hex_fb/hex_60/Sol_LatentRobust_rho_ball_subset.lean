-- Prove2me | solution 1 for LatentRobust.rho_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:35:19.229638+00:00
-- url     : https://prove2.me/submissions/5d7dad5a-71fc-4afe-a602-d8c471398e46

import Mathlib
import Definitions.hex_15.hex_75.Def_LatentRobust_lpNorm

open LatentRobust

namespace LatentRobustAux

theorem inv_lip (φ : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hφ : Differentiable ℝ φ)
    (hφc : ∀ t, c ≤ deriv φ t) (a b : ℝ) :
    |Function.invFun φ a - Function.invFun φ b| ≤ |a - b| / c := by
  have hmv : ∀ s t : ℝ, s ≤ t → c * (t - s) ≤ φ t - φ s := fun s t hst =>
    convex_univ.mul_sub_le_image_sub_of_le_deriv hφ.continuous.continuousOn
      hφ.differentiableOn (fun x _ => hφc x) s (Set.mem_univ _) t (Set.mem_univ _) hst
  have hsurj : ∀ y, ∃ t, φ t = y := by
    intro y
    have h1 : ∃ t, φ t ≤ y := by
      refine ⟨-(|φ 0 - y| / c), ?_⟩
      have h := hmv (-(|φ 0 - y| / c)) 0 (by
        have : 0 ≤ |φ 0 - y| / c := div_nonneg (abs_nonneg _) hc.le
        linarith)
      have h2 : c * (0 - -(|φ 0 - y| / c)) = |φ 0 - y| := by field_simp; ring
      rw [h2] at h
      linarith [le_abs_self (φ 0 - y)]
    have h2 : ∃ t, y ≤ φ t := by
      refine ⟨|φ 0 - y| / c, ?_⟩
      have h := hmv 0 (|φ 0 - y| / c) (div_nonneg (abs_nonneg _) hc.le)
      have h2 : c * (|φ 0 - y| / c - 0) = |φ 0 - y| := by field_simp; ring
      rw [h2] at h
      linarith [neg_abs_le (φ 0 - y)]
    exact mem_range_of_exists_le_of_exists_ge hφ.continuous h1 h2
  have ha := Function.invFun_eq (hsurj a)
  have hb := Function.invFun_eq (hsurj b)
  rw [le_div_iff₀ hc]
  rcases le_total (Function.invFun φ a) (Function.invFun φ b) with h | h
  · have := hmv _ _ h
    rw [ha, hb] at this
    rw [abs_of_nonpos (by linarith)]
    linarith [neg_abs_le (a - b)]
  · have := hmv _ _ h
    rw [ha, hb] at this
    rw [abs_of_nonneg (by linarith)]
    linarith [le_abs_self (a - b)]

end LatentRobustAux

theorem solution {d : ℕ} (φ : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hφ : Differentiable ℝ φ)
    (hφc : ∀ t, c ≤ deriv φ t) (x : Fin d → ℝ) (ε : ℝ) :
    (fun u : Fin d → ℝ => fun i => Function.invFun φ (u i)) ''
        {x' : Fin d → ℝ | lpNorm 2 (x' - x) ≤ ε} ⊆
      {v : Fin d → ℝ | lpNorm 2 (v - fun i => Function.invFun φ (x i)) ≤ ε / c} := by
  rintro _ ⟨u, hu, rfl⟩
  have hu' : (∑ i, |u i - x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ε := hu
  show (∑ i, |Function.invFun φ (u i) - Function.invFun φ (x i)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ε / c
  rw [← Real.sqrt_eq_rpow] at hu' ⊢
  have hS : 0 ≤ ∑ i, |u i - x i| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hle : ∑ i, |Function.invFun φ (u i) - Function.invFun φ (x i)| ^ (2 : ℝ) ≤
      (∑ i, |u i - x i| ^ (2 : ℝ)) / c ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := LatentRobustAux.inv_lip φ c hc hφ hφc (u i) (x i)
    rw [Real.rpow_two, Real.rpow_two, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc Real.sqrt (∑ i, |Function.invFun φ (u i) - Function.invFun φ (x i)| ^ (2 : ℝ))
      ≤ Real.sqrt ((∑ i, |u i - x i| ^ (2 : ℝ)) / c ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (∑ i, |u i - x i| ^ (2 : ℝ)) / c := by
        rw [Real.sqrt_div hS, Real.sqrt_sq hc.le]
    _ ≤ ε / c := div_le_div_of_nonneg_right hu' hc.le
