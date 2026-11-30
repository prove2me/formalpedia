-- Prove2me | Theorems.hex_3b.hex_76.Thm_TaoFivePrimes_rh_batch01_height_dirichlet_binning26
-- name    : TaoFivePrimes.rh_batch01_height_dirichlet_binning26
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T20:43:51.768976+00:00
-- url     : https://prove2.me/theorems/3b762b73-62ce-45e0-85e8-d886a7e423a4
-- title:
--   TaoFivePrimes.rh_batch01_height_dirichlet_binning26
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms39937 through41472. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_34.hex_70.Def_TaoFivePrimes_RHBatch01DirichletValues26
import Definitions.hex_6f.hex_44.Def_TaoFivePrimes_RHBatch01DirichletBins26

theorem TaoFivePrimes.rh_batch01_height_dirichlet_binning26 :
  RHHighDirichletBinning.bins RHBatch01DirichletValues26.rows.flatten=
    RHBatch01DirichletBins26.values.map RHHighDirichletBinning.decode := by sorry
