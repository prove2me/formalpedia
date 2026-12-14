-- Prove2me | solution 1 for GaspariniIacopetta2026.phi_strictConvexOn
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:16:26.552776+00:00
-- url     : https://prove2.me/submissions/7df5c6ee-f0d3-44a0-87fa-b3004555a2b4

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib
open GaspariniIacopetta2026

open Finset

theorem solution (al : ℝ) (hal : 0 < al) :
    StrictConvexOn ℝ (Set.Ioi 0) (phi al) := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < 1 - Real.exp (-x) := fun x hx =>
    sub_pos.2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hphi : ∀ x : ℝ, 0 < x → phi al x = Real.exp (x - al * Real.log (1 - Real.exp (-x))) := by
    intro x hx
    unfold phi; rw [Real.rpow_def_of_pos (hpos x hx), ← Real.exp_add]; congr 1; ring
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [Set.mem_Ioi] at hx hy
  have hz : 0 < a*x + b*y := by positivity
  simp only [smul_eq_mul]
  rw [hphi _ hz, hphi _ hx, hphi _ hy]
  have hu := hpos x hx
  have hv := hpos y hy
  have hw : a*(1 - Real.exp (-x)) + b*(1 - Real.exp (-y)) < 1 - Real.exp (-(a*x+b*y)) := by
    have := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
      (by intro h; apply hxy; linarith) ha hb hab
    simp only [smul_eq_mul] at this
    have e : -(a*x+b*y) = a*(-x) + b*(-y) := by ring
    rw [e]; nlinarith [this]
  have hlog : a * Real.log (1 - Real.exp (-x)) + b * Real.log (1 - Real.exp (-y))
      < Real.log (1 - Real.exp (-(a*x+b*y))) := by
    have h1 := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 hv) ha.le hb.le hab
    simp only [smul_eq_mul] at h1
    have h2 := Real.log_lt_log (by positivity) hw
    linarith
  calc Real.exp (a*x+b*y - al * Real.log (1 - Real.exp (-(a*x+b*y))))
      < Real.exp (a * (x - al * Real.log (1 - Real.exp (-x))) + b * (y - al * Real.log (1 - Real.exp (-y)))) := by
        apply Real.exp_lt_exp.2; nlinarith [mul_lt_mul_of_pos_left hlog hal]
    _ ≤ a * Real.exp (x - al * Real.log (1 - Real.exp (-x))) + b * Real.exp (y - al * Real.log (1 - Real.exp (-y))) := by
        have := convexOn_exp.2 (Set.mem_univ (x - al * Real.log (1 - Real.exp (-x))))
          (Set.mem_univ (y - al * Real.log (1 - Real.exp (-y)))) ha.le hb.le hab
        simpa [smul_eq_mul] using this


