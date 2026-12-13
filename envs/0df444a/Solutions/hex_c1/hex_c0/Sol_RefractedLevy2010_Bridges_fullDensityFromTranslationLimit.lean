-- Prove2me | solution 1 for RefractedLevy2010.Bridges.fullDensityFromTranslationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:21:26.013985+00:00
-- url     : https://prove2.me/submissions/6d106fd7-8caa-4abd-969f-6504ab090cc4

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b p r x y : ℝ) (hp : 0 < p) (hpr : p < r) :
    (h V δ b p x / (p*Real.exp ((p-r)*b)/(r-p))) *
      (if b ≤ y then Real.exp (-r*y)/δ else tailLaplace (fun z => deriv W (z-y)) r b) -
      kernel W V δ b x y = fullDensity W V δ b p r x y := by
  have hInv : (p*Real.exp ((p-r)*b)/(r-p))⁻¹ = (r-p)/p*Real.exp (-((p-r)*b)) := by
    rw [Real.exp_neg]
    field_simp [hp.ne',(sub_pos.mpr hpr).ne',(Real.exp_pos _).ne']
  rw [div_eq_mul_inv (h V δ b p x),hInv,fullDensity]
  by_cases hy : b ≤ y
  · simp only [if_pos hy]
    have hExp : Real.exp (-((p-r)*b))*Real.exp (-r*y) =
        Real.exp (-p*b)*Real.exp (-r*(y-b)) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    simp only [div_eq_mul_inv]
    linear_combination (h V δ b p x*((r-p)*p⁻¹)*δ⁻¹)*hExp
  · simp only [if_neg hy]
    have hExp : Real.exp (-((p-r)*b)) = Real.exp (-p*b)*Real.exp (r*b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    ring
