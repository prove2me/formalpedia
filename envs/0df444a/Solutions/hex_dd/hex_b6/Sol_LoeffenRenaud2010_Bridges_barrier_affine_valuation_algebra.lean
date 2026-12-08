-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_affine_valuation_algebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:17:23.982805+00:00
-- url     : https://prove2.me/submissions/bd5b0951-9e49-4be7-9cc8-b6cc34d941f6

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set intervalIntegral AvramDividend.Classical
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K b x : ℝ)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hW : IntervalIntegrable W volume 0 x)
    (hI : IntervalIntegrable (LoeffenRenaud2010.integratedScale W) volume 0 x) :
    let I := LoeffenRenaud2010.integratedScale W
    let d := scaleDeriv W b
    LoeffenRenaud2010.barrierValue W q m S K b x =
      divE 1 d * W x +
      S * (1 + q*I x - divE (q * W b) d * W x) +
      K * (x - m*I x + q*(∫ y in (0 : ℝ)..x, I y) -
        divE (1 - m*W b + q*I b) d * W x) := by
  let I := LoeffenRenaud2010.integratedScale W
  let d := scaleDeriv W b
  change _ = divE 1 d * W x +
      S * (1 + q*I x - divE (q * W b) d * W x) +
      K * (x - m*I x + q*(∫ y in (0 : ℝ)..x, I y) -
        divE (1 - m*W b + q*I b) d * W x)
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x :=
    intervalIntegrable_const
  have H (y : ℝ) : LoeffenRenaud2010.A W q m S K y =
      K * (1 - m*W y + q*I y) + (S*q)*W y := rfl
  have hA : (∫ y in (0 : ℝ)..x, LoeffenRenaud2010.A W q m S K y) =
      K * (x - m*I x + q*(∫ y in (0 : ℝ)..x, I y)) + (S*q)*I x := by
    simp_rw [H]
    rw [intervalIntegral.integral_add
      (((hc.sub (hW.const_mul m)).add (hI.const_mul q)).const_mul K) (hW.const_mul (S*q)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc.sub (hW.const_mul m)) (hI.const_mul q),
      intervalIntegral.integral_sub hc (hW.const_mul m),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [I,LoeffenRenaud2010.integratedScale]
  rw [LoeffenRenaud2010.barrierValue, if_neg (not_lt_of_ge hx), if_pos hxb,
    LoeffenRenaud2010.base, if_neg (not_lt_of_ge hx), hA]
  simp only [LoeffenRenaud2010.F,H,show scaleDeriv W b = d from rfl,divE]
  split_ifs
  · ring
  · ring
