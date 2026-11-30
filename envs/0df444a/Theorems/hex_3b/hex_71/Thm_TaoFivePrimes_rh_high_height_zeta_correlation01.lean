-- Prove2me | Theorems.hex_3b.hex_71.Thm_TaoFivePrimes_rh_high_height_zeta_correlation01
-- name    : TaoFivePrimes.rh_high_height_zeta_correlation01
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:10:18.239445+00:00
-- url     : https://prove2.me/theorems/3b71c6a9-0057-46f8-a2ab-8260e792026b
-- title:
--   TaoFivePrimes.rh_high_height_zeta_correlation01
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order1, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_37.hex_c1.Def_TaoFivePrimes_RHHighFFTPositive01
import Definitions.hex_1c.hex_8d.Def_TaoFivePrimes_RHHighZetaCorrelationOutput01

theorem TaoFivePrimes.rh_high_height_zeta_correlation01 :
  RHHighZetaCorrelation.output 1 RHHighFFTPositive01.rows.flatten=
    RHHighZetaCorrelation.decode RHHighZetaCorrelationOutput01.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHHighZetaCorrelation.sample RHHighFFTPositive01.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHHighZetaCorrelation.sample RHHighFFTPositive01.rows.flatten j).2|≤(2:Int)^100 := by sorry
