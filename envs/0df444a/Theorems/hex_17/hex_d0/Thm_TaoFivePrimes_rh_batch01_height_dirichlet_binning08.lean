-- Prove2me | Theorems.hex_17.hex_d0.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_binning08
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_binning08
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T17:02:55.90488+00:00
-- url     : https://prove2.me/theorems/17d01975-9543-4b7a-840f-4b13b71fb2b8
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_binning08
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms12289 through13824. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_9e.hex_10.Def_TaoFivePrimes_RHBatch01DirichletValues08
import Definitions.hex_da.hex_32.Def_TaoFivePrimes_RHBatch01DirichletBins08

theorem TaoFivePrimes.rh_batch01_height_dirichlet_binning08 :
  RHHighDirichletBinning.bins RHBatch01DirichletValues08.rows.flatten=
    RHBatch01DirichletBins08.values.map RHHighDirichletBinning.decode := by sorry
