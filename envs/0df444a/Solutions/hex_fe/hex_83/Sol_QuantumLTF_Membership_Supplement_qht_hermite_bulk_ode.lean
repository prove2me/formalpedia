-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_hermite_bulk_ode
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T11:40:46.385181+00:00
-- url     : https://prove2.me/submissions/e79b834d-62ef-4620-bacf-b110c82ae9df

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_7a.hex_72.Thm_QuantumLTF_Membership_Supplement_qht_wave_hasDerivAt
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq

open QuantumLTF.Membership.Supplement Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem hermite_position_recurrence (k : ℕ) (x : ℝ) :
    x*section5_hermite_wave k x = Real.sqrt ((k:ℝ)+1)*section5_hermite_wave (k+1) x +
      Real.sqrt (k:ℝ)*section5_hermite_wave (k-1) x := by
  have H := x_mul_h1D_eq k x
  have h (y : ℝ) : (if k = 0 then 0 else Real.sqrt (k:ℝ)*y) = Real.sqrt (k:ℝ)*y := by
    by_cases hk : k = 0 <;> simp [hk]
  rw [h] at H
  unfold section5_hermite_wave
  linear_combination Real.sqrt (phi x)*H

private theorem hermite_wave_lower (k : ℕ) (x : ℝ) :
    HasDerivAt (section5_hermite_wave k) (Real.sqrt (k:ℝ)*section5_hermite_wave (k-1) x -
      x/2*section5_hermite_wave k x) x := by
  have H := qht_wave_hasDerivAt k x
  convert H using 1
  linear_combination -(1/2)*hermite_position_recurrence k x

theorem solution (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (section5_hermite_wave k))
      ((x^2/4-((k:ℝ)+1/2))*section5_hermite_wave k x) x := by
  have H (y : ℝ) := (hermite_wave_lower k y).deriv
  rw [funext H]
  let f := section5_hermite_wave
  have hx : HasDerivAt (fun t : ℝ => t/2) (1/2) x := (hasDerivAt_id x).div_const 2
  have H := ((hermite_wave_lower (k-1) x).const_mul (Real.sqrt (k:ℝ))).sub
    (hx.mul (hermite_wave_lower k x))
  have H' : HasDerivAt (fun t => Real.sqrt (k:ℝ)*f (k-1) t-t/2*f k t)
      (Real.sqrt (k:ℝ)*(Real.sqrt ((k-1:ℕ):ℝ)*f (k-1-1) x-x/2*f (k-1) x)-
        ((1/2)*f k x+x/2*(Real.sqrt (k:ℝ)*f (k-1) x-x/2*f k x))) x := H
  have E : (Real.sqrt (k:ℝ)*(Real.sqrt ((k-1:ℕ):ℝ)*f (k-1-1) x-x/2*f (k-1) x)-
        ((1/2)*f k x+x/2*(Real.sqrt (k:ℝ)*f (k-1) x-x/2*f k x))) =
      (x^2/4-((k:ℝ)+1/2))*f k x := by
    cases k with
    | zero => norm_num <;> ring
    | succ k =>
      have h := hermite_position_recurrence k x
      have Hs : (Real.sqrt ((k:ℝ)+1))^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
      push_cast
      try simp only [Nat.succ_sub_one]
      rw [show (Real.sqrt ((k:ℝ)+1) *
          (Real.sqrt (k:ℝ)*f (k-1) x-x/2*f k x)) =
          Real.sqrt ((k:ℝ)+1)*(x/2*f k x-Real.sqrt ((k:ℝ)+1)*f (k+1) x) by
        unfold f
        linear_combination -(Real.sqrt ((k:ℝ)+1))*h]
      nlinarith [congrArg (fun y : ℝ => y*f (k+1) x) Hs]
  exact E ▸ H'
