-- Prove2me | Theorems.hex_02.hex_8a.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block25
-- name    : TaoFivePrimes.rh_high_height_moment_arithmetic_block25
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:05:27.830003+00:00
-- url     : https://prove2.me/theorems/028a3756-0afa-441d-aeb6-0bd44c50da32
-- title:
--   TaoFivePrimes.rh_high_height_moment_arithmetic_block25
-- statement:
--   Exact integer accuracy for26 normalized moment orders at512 gamma samples, indices12800 through13311. All values are checked against the full rational gamma algorithm, using32 separate16-sample kernel proofs. This arithmetic equality makes no analytic, zero-count or RH claim.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Ordinary rational arithmetic and factorial-normalized moments. Surrounding attribution: sometik179 c9908072-d99a-4431-aad8-a72c6352619a, Gabewhigham.

import Mathlib
import Definitions.hex_5f.hex_02.Def_TaoFivePrimes_RHHighNormalizedMomentArithmetic
import Definitions.hex_38.hex_bf.Def_TaoFivePrimes_RHHighMomentValues25
import Theorems.hex_d5.hex_f0.Thm_TaoFivePrimes_rh_high_height_moment_arithmetic_block24

theorem TaoFivePrimes.rh_high_height_moment_arithmetic_block25 :
  ∀ c : Nat, c < 32 → ∀ j : Nat, j < 16 → ∀ k : Nat, k < 26 →
  RHHighMomentArithmetic.moment (12800+c*16+j) (RHHighGammaArithmetic.compute (12800+c*16+j)) k =
  (((((((RHHighMomentValues25.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168, ((((((RHHighMomentValues25.rows[c]?).getD [])[j]?).getD 0)/79228162514264337593543950336^(2*k+1)%79228162514264337593543950336:Nat):Int)-39614081257132168796771975168) := by sorry
