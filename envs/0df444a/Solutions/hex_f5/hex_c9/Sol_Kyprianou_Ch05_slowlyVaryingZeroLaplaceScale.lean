-- Prove2me | solution 1 for Kyprianou.Ch05.slowlyVaryingZeroLaplaceScale
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:11:31.886748+00:00
-- url     : https://prove2.me/submissions/22efcd9d-fac7-4ac6-a11b-640e69b6af21

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open Filter Set Kyprianou.Ch05
set_option autoImplicit false

theorem solution (f L : Real → Real) (rho : Real) (hL : SlowlyVaryingAtZero L)
    (h : Tendsto (fun t => f t/(t^(-rho)*L (1/t))) atTop (nhds 1))
    (k : Real) (hk : 0 < k) :
    Tendsto (fun t => f (k*t)/(t^(-rho)*L (1/t))) atTop (nhds (k^(-rho))) := by
  obtain ⟨hpos, hlim⟩ := hL
  have h1 : Tendsto (fun t => f (k*t)/((k*t)^(-rho)*L (1/(k*t)))) atTop (nhds 1) :=
    h.comp (tendsto_id.const_mul_atTop hk)
  have h3 : Tendsto (fun t : Real => L ((1/k) * (1/t)) / L (1/t)) atTop (nhds 1) := by
    have := (hlim (1/k) (by positivity)).comp
      (show Tendsto (fun t : Real => 1/t) atTop (nhdsWithin 0 (Ioi 0)) by
        simpa [one_div] using tendsto_inv_atTop_nhdsGT_zero)
    rw [Real.rpow_zero] at this
    exact this
  have hprod := (h1.mul_const (k ^ (-rho))).mul h3
  rw [one_mul, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : Real)] with t ht
  have hkt : 0 < k * t := by positivity
  have hL1 : 0 < L (1 / (k * t)) := hpos _ (by positivity)
  have hL2 : 0 < L (1 / t) := hpos _ (by positivity)
  have hk' : 0 < k ^ (-rho) := Real.rpow_pos_of_pos hk _
  have ht' : 0 < t ^ (-rho) := Real.rpow_pos_of_pos ht _
  have e : (1/k) * (1/t) = 1 / (k * t) := by field_simp
  simp only [e]
  rw [Real.mul_rpow hk.le ht.le]
  field_simp
