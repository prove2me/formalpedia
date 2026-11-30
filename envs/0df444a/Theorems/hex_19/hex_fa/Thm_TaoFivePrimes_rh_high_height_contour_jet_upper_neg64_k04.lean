-- Prove2me | Theorems.hex_19.hex_fa.Thm_TaoFivePrimes_rh_high_height_contour_jet_upper_neg64_k04
-- name    : TaoFivePrimes.rh_high_height_contour_jet_upper_neg64_k04
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T08:34:07.541253+00:00
-- url     : https://prove2.me/theorems/19fa230a-31d8-408e-8af4-f939afb44b1e
-- title:
--   TaoFivePrimes.rh_high_height_contour_jet_upper_neg64_k04
-- statement:
--   All2048 actual polynomial Taylor coefficients of order4 on the upper contour grid starting atx=-64 are enclosed by the decoded FFT outputs with error at most10^(-12). Combines accepted exact reference/input/convolution certificates with the accepted generic analytic bridge. No winding, zero count or RH assertion.
-- source:
--   Platt DOI10.1090/mcom/3198; Bluestein convolution. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_c2.hex_12.Def_TaoFivePrimes_RHHighPolynomialJet
import Definitions.hex_d6.hex_23.Def_TaoFivePrimes_RHHighContourVector
import Definitions.hex_d4.hex_d4.Def_TaoFivePrimes_RHHighContourOutputUpperNeg64K04

theorem TaoFivePrimes.rh_high_height_contour_jet_upper_neg64_k04 (j : Nat) (hj:j<2048) :
 ‖RHHighPolynomialJet.jet (-64+(1/2:ℂ)*Complex.I+(j:ℂ)/32) (1/32) 4-
 RHHighContourVector.value (RHHighContourVector.decode (((RHHighContourOutputUpperNeg64K04.rows.flatten)[j]?).getD 0))‖≤1/10^12 := by sorry
