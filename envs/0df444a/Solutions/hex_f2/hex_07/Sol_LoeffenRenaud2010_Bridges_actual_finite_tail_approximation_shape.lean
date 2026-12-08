-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_tail_approximation_shape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:05:21.850476+00:00
-- url     : https://prove2.me/submissions/32bd1829-eda8-41f5-85ca-a9abbc664f0b

import Theorems.hex_70.hex_94.Thm_LoeffenRenaud2010_Bridges_actual_shifted_finite_levy_tail
import Theorems.hex_8d.hex_81.Thm_LoeffenRenaud2010_Bridges_log_convex_tail_add_exponential
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Function

open Set MeasureTheory AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (δ r σ : ℝ) (hδ : 0 < δ) (hr : 0 < r)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (hLC : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail ν)) :
    let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
    let T := fun x : ℝ => LoeffenRenaud2010.jumpTail η x + (σ^2*r^2/2)*Real.exp (-r*x)
    (∀ x ≥ 0, 0 ≤ T x) ∧ (∃ B : ℝ, ∀ x > 0, T x ≤ B) ∧ LoeffenRenaud2010.LogConvex T := by
  let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
  let w := σ^2*r^2/2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  obtain ⟨hFin,_,hShift⟩ := LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail ν δ hδ hν
  change η univ < ⊤ at hFin
  change ∀ x ≥ (0 : ℝ), LoeffenRenaud2010.jumpTail η x = LoeffenRenaud2010.jumpTail ν (x+δ) at hShift
  have hL : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail η) := by
    rcases hLC with hz | ⟨hp,hc⟩
    · exact Or.inl (fun x hx => (hShift x hx.le).trans (hz (x+δ) (add_pos hx hδ)))
    · right
      refine ⟨fun x hx => (hShift x hx.le).symm ▸ hp (x+δ) (add_pos hx hδ), ?_⟩
      refine ⟨convex_Ioi _,?_⟩
      intro x hx y hy a b ha hb hab
      have hxy : 0 < a*x+b*y := by
        exact mem_Ioi.mp (by simpa only [smul_eq_mul] using (convex_Ioi (0 : ℝ) hx hy ha hb hab))
      change Real.log (LoeffenRenaud2010.jumpTail η (a*x+b*y)) ≤
        a*Real.log (LoeffenRenaud2010.jumpTail η x)+b*Real.log (LoeffenRenaud2010.jumpTail η y)
      rw [hShift _ hxy.le, hShift _ (mem_Ioi.mp hx).le, hShift _ (mem_Ioi.mp hy).le]
      have he : a*(x+δ)+b*(y+δ) = a*x+b*y+δ := by
        linear_combination δ*hab
      have H := hc.2 (show x+δ ∈ Ioi 0 from add_pos hx hδ)
        (show y+δ ∈ Ioi 0 from add_pos hy hδ) ha hb hab
      simpa only [smul_eq_mul,he] using H
  refine ⟨fun x _ => add_nonneg ENNReal.toReal_nonneg (mul_nonneg hw (Real.exp_nonneg _)), ?_,
    LoeffenRenaud2010.Bridges.log_convex_tail_add_exponential (LoeffenRenaud2010.jumpTail η) w r hw hL⟩
  refine ⟨(η univ).toReal+w,fun x hx => add_le_add ?_ ?_⟩
  · exact ENNReal.toReal_mono hFin.ne (measure_mono (subset_univ _))
  · calc
      w*Real.exp (-r*x) ≤ w*1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hx.le)) hw
      _ = w := mul_one _
