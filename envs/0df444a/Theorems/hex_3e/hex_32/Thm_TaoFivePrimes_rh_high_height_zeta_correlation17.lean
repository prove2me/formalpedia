-- Prove2me | Theorems.hex_3e.hex_32.Thm_TaoFivePrimes_rh_high_height_zeta_correlation17
-- name    : TaoFivePrimes.rh_high_height_zeta_correlation17
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T07:10:46.974928+00:00
-- url     : https://prove2.me/theorems/3e32097c-c442-43df-a879-3bc8bf0ca93c
-- title:
--   TaoFivePrimes.rh_high_height_zeta_correlation17
-- statement:
--   Exact verification of1025 unrounded complex binned correlations for Taylor order17, using the proposed128-bit global bin coefficients and proposed80-bit gamma DFT values. Three packed272-bit integer convolutions, unbiased with verified sums, are compared with the complete proposed output list. The gamma input magnitudes are also checked. This exact finite arithmetic theorem needs the separate binning, gamma-DFT soundness and analytic-error proofs before use in signs, a count or RH.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_a1.hex_81.Def_TaoFivePrimes_RHHighZetaCorrelation
import Definitions.hex_7d.hex_3c.Def_TaoFivePrimes_RHHighFFTPositive17
import Definitions.hex_40.hex_3c.Def_TaoFivePrimes_RHHighZetaCorrelationOutput17

theorem TaoFivePrimes.rh_high_height_zeta_correlation17 :
  RHHighZetaCorrelation.output 17 RHHighFFTPositive17.rows.flatten=
    RHHighZetaCorrelation.decode RHHighZetaCorrelationOutput17.rows.flatten ∧
  ∀ j:Nat,j<1954 → |(RHHighZetaCorrelation.sample RHHighFFTPositive17.rows.flatten j).1|≤(2:Int)^100 ∧
    |(RHHighZetaCorrelation.sample RHHighFFTPositive17.rows.flatten j).2|≤(2:Int)^100 := by sorry
