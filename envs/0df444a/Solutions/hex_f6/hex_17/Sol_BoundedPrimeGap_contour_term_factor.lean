-- Prove2me | solution 1 for BoundedPrimeGap.contour_term_factor
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T10:50:02.851545+00:00
-- url     : https://prove2.me/submissions/e8cf914f-0950-418d-be51-9369da958a5d

import Mathlib
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour

open Filter Topology Set MeasureTheory Complex Real Asymptotics
open scoped Interval BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
open BoundedPrimeGap

/-- For positive reals, (x:ℂ)^s = exp(s * log x). -/
lemma cpow_pos_eq_exp (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = Complex.exp (s * (Real.log x : ℂ)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
  rw [ofReal_log hx.le]
  ring

/-- Core cpow factorization. -/
lemma cpow_factor_core (r d D : ℝ) (hr : 0 < r) (hd : 0 < d) (hD : 0 < D) (s : ℂ) :
    ((r : ℂ) ^ s)⁻¹ * ((D / d : ℝ) : ℂ) ^ s = ((d * r / D : ℝ) : ℂ) ^ (-s) := by
  rw [cpow_pos_eq_exp r hr s, cpow_pos_eq_exp (D/d) (div_pos hD hd) s,
      cpow_pos_eq_exp (d*r/D) (div_pos (mul_pos hd hr) hD) (-s)]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.log_div hD.ne' hd.ne', Real.log_div (mul_ne_zero hd.ne' hr.ne') hD.ne']
  rw [Real.log_mul hd.ne' hr.ne']
  push_cast
  ring

/-- A single L-series term times the contour kernel equals (a_r/r) · x_r^{-s} / s^{m+1},
    where x_r = dr/D.  This is the linchpin of the Phase D sum-integral interchange. -/

theorem solution {k : ℕ} (h : Fin k → ℕ) (d r : ℕ) (hd : d ≠ 0) (hr : r ≠ 0)
    (D : ℝ) (hD : 0 < D) (s : ℂ) :
    LSeries.term (zhangA1Series h d) (1 + s) r * (D / (d : ℝ) : ℂ) ^ s / s ^ (zhangK + zhangL0 + 1) =
      (zhangA1Series h d r / (r : ℂ)) * (((d : ℝ) * r / D : ℝ) : ℂ) ^ (-s) /
        s ^ (zhangK + zhangL0 + 1) := by
  rw [LSeries.term_of_ne_zero hr]
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hrne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hrpos.ne'
  have hcore := cpow_factor_core (r : ℝ) (d : ℝ) D hrpos hdpos hD s
  have hpow : ((r : ℂ) ^ (1 + s)) = (r : ℂ) * (r : ℂ) ^ s := by
    rw [cpow_add _ _ hrne, cpow_one]
  rw [hpow]
  rw [show (D / (d : ℝ) : ℂ) = ((D / (d : ℝ) : ℝ) : ℂ) by norm_num]
  rw [← hcore]
  norm_num
  ring
