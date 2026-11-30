-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityNormalisedBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:38:54.104591+00:00
-- url     : https://prove2.me/submissions/6336e1a3-a4b8-4f3f-bfbb-ca663c1ab3e6

import Mathlib
import Theorems.hex_aa.hex_03.Thm_Kyprianou_Ch05_monotoneDensitySecantBounds
open MeasureTheory Set
open scoped ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- A common positive multiplier preserves both neighbouring secant bounds. -/
theorem solution (U : Measure Real) (u L : Real → Real) (rho a x b : Real)
    (hx : 0 < x) (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hL : 0 < L x) (hr : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z => ENNReal.ofReal (u z)))
    (hNonnegative : ∀ z : Real, 0 ≤ z → 0 ≤ u z)
    (hLocallyFinite : ∀ z : Real, U (Icc 0 z) < ⊤)
    (hm : MonotoneOn u (Icc (a*x) (b*x)) ∨ AntitoneOn u (Icc (a*x) (b*x))) :
    let F := fun z => (U (Icc 0 z)).toReal
    let C := x^rho*L x/Real.Gamma (1+rho)
    let A := (F x/C - F (a*x)/C)/(1-a)
    let B := (F (b*x)/C - F x/C)/(b-1)
    min A B ≤ u x*x/C ∧ u x*x/C ≤ max A B := by
  let F := fun z : Real => (U (Icc 0 z)).toReal
  let C := x^rho*L x/Real.Gamma (1+rho)
  let P := (F x-F (a*x))/(x-a*x)
  let Q := (F (b*x)-F x)/(b*x-x)
  have hc : 0 < C := div_pos (mul_pos (Real.rpow_pos_of_pos hx _) hL)
    (Real.Gamma_pos_of_pos (by linarith))
  have hax : a*x < x := by nlinarith
  have hxb : x < b*x := by nlinarith
  have h := monotoneDensitySecantBounds U u (a*x) x (b*x)
    (mul_nonneg ha.le hx.le) hax hxb hDensity hNonnegative hLocallyFinite hm
  change min P Q ≤ u x ∧ u x ≤ max P Q at h
  have hP : (F x/C-F (a*x)/C)/(1-a) = P*(x/C) := by
    dsimp [P]
    rw [show x-a*x = (1-a)*x by ring]
    field_simp [hc.ne',hx.ne',sub_ne_zero.mpr (ne_of_gt ha1)]
  have hQ : (F (b*x)/C-F x/C)/(b-1) = Q*(x/C) := by
    dsimp [Q]
    rw [show b*x-x = (b-1)*x by ring]
    field_simp [hc.ne',hx.ne',sub_ne_zero.mpr (ne_of_gt hb)]
  change min ((F x/C-F (a*x)/C)/(1-a)) ((F (b*x)/C-F x/C)/(b-1)) ≤
    u x*x/C ∧ u x*x/C ≤
      max ((F x/C-F (a*x)/C)/(1-a)) ((F (b*x)/C-F x/C)/(b-1))
  rw [hP,hQ, mul_div_assoc]
  have hk : 0 ≤ x/C := (div_pos hx hc).le
  rcases le_total P Q with hp|hq
  · rw [min_eq_left hp,max_eq_right hp] at h
    rw [min_eq_left (mul_le_mul_of_nonneg_right hp hk),
      max_eq_right (mul_le_mul_of_nonneg_right hp hk)]
    exact ⟨mul_le_mul_of_nonneg_right h.1 hk,mul_le_mul_of_nonneg_right h.2 hk⟩
  · rw [min_eq_right hq,max_eq_left hq] at h
    rw [min_eq_right (mul_le_mul_of_nonneg_right hq hk),
      max_eq_left (mul_le_mul_of_nonneg_right hq hk)]
    exact ⟨mul_le_mul_of_nonneg_right h.1 hk,mul_le_mul_of_nonneg_right h.2 hk⟩
