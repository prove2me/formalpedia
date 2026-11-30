-- Prove2me | Theorems.hex_34.hex_b6.Thm_TaoFivePrimes_rh_high_height_dirichlet_arithmetic27
-- name    : TaoFivePrimes.rh_high_height_dirichlet_arithmetic27
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:46:56.525349+00:00
-- url     : https://prove2.me/theorems/34b65b67-6819-41bc-b42f-584aabc02cc3
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_arithmetic27
-- statement:
--   Exact finite arithmetic for Dirichlet terms41473 through43008. It checks the logarithm/phase/exp guards, a quantitative frequency-bin margin, bin<=928, and the proposed128-bit weight/offset/bin integers. No analytic accuracy or RH conclusion is assumed.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_d6.hex_21.Def_TaoFivePrimes_RHHighDirichletArithmetic
import Definitions.hex_86.hex_fb.Def_TaoFivePrimes_RHHighDirichletValues27

theorem TaoFivePrimes.rh_high_height_dirichlet_arithmetic27 :
  ∀ c : Nat, c < 96 → ∀ j : Nat, j < 16 →
  let n : Nat := 41473+16*c+j
  let v := RHHighDirichletArithmetic.compute n
  let p : Nat := (((RHHighDirichletValues27.rows[c/32]?).getD [])[16*(c%32)+j]?).getD 0
  RHHighDirichletArithmetic.guard n v=true ∧
  2*(RHHighDirichletArithmetic.delta n).natAbs+2^100≤RHHighLogData.D ∧ RHHighDirichletArithmetic.bin n≤928 ∧
  v.gammaRe=((p%2^160:Nat):Int)-2^159 ∧
  v.gammaIm=((p/2^160%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.delta n=((p/(2^160)^2%2^160:Nat):Int)-2^159 ∧
  RHHighDirichletArithmetic.bin n=p/(2^160)^3 := by sorry
