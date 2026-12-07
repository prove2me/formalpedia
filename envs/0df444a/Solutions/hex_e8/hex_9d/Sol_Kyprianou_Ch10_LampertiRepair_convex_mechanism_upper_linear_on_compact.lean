-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.convex_mechanism_upper_linear_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T13:59:58.631583+00:00
-- url     : https://prove2.me/submissions/b83216e5-5587-4067-90b2-3d78fc1386c5

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ici 0) f) (h0 : f 0 ≤ 0) (R : ℝ) (hR : 0 < R) :
    ∃ C ≥ 0, ∀ z ∈ Icc (0 : ℝ) R, f z ≤ C*z := by
  let C := max 0 (f R/R)
  refine ⟨C,le_max_left _ _,?_⟩
  intro z hz
  have ha : 0 ≤ z/R := div_nonneg hz.1 hR.le
  have hb : 0 ≤ 1 - z/R :=
    sub_nonneg.mpr ((div_le_iff₀ hR).mpr (by simpa using hz.2))
  have h := hf.2 (show R ∈ Ici (0:ℝ) from hR.le) (show (0:ℝ) ∈ Ici 0 by simp)
    ha hb (show z/R + (1-z/R) = 1 by ring)
  have he : (z/R) • R + (1-z/R) • (0:ℝ) = z := by
    rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hR.ne']
  rw [he,smul_eq_mul,smul_eq_mul] at h
  calc
    f z ≤ (z/R)*f R + (1-z/R)*f 0 := h
    _ ≤ (z/R)*f R := by linarith [mul_nonpos_of_nonneg_of_nonpos hb h0]
    _ = (f R/R)*z := by ring
    _ ≤ C*z := mul_le_mul_of_nonneg_right (le_max_right _ _) hz.1
