-- Prove2me | Theorems.hex_0e.hex_1b.Thm_TaoFivePrimes_rh_high_height_dirichlet_binning05
-- name    : TaoFivePrimes.rh_high_height_dirichlet_binning05
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T04:02:14.327998+00:00
-- url     : https://prove2.me/theorems/0e1b1520-cce5-44da-a3e6-d0dbc1b6c9ff
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_binning05
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms7681 through9216. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_f0.hex_ad.Def_TaoFivePrimes_RHHighDirichletValues05
import Definitions.hex_1e.hex_94.Def_TaoFivePrimes_RHHighDirichletBins05

theorem TaoFivePrimes.rh_high_height_dirichlet_binning05 :
  RHHighDirichletBinning.bins RHHighDirichletValues05.rows.flatten=
    RHHighDirichletBins05.values.map RHHighDirichletBinning.decode := by sorry
