-- Prove2me | Theorems.hex_1d.hex_77.Thm_TaoFivePrimes_rh_high_height_dirichlet_binning22
-- name    : TaoFivePrimes.rh_high_height_dirichlet_binning22
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-15T05:36:33.080259+00:00
-- url     : https://prove2.me/theorems/1d775098-d501-4f65-802e-46895f02e9a0
-- title:
--   TaoFivePrimes.rh_high_height_dirichlet_binning22
-- statement:
--   Exact accumulation of24 normalized Taylor coefficients from the proposed128-bit weight components and bin offsets for Dirichlet terms33793 through35328. Each ordinary integer offset power is rounded as in the defined algorithm. This theorem asserts an exact finite equality and requires the separate accepted input-arithmetic and analytic bounds before use in Fourier reconstruction.
-- source:
--   Platt DOI10.1090/mcom/3198, binned Taylor/Fourier reconstruction. Original surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Mathlib
import Definitions.hex_77.hex_49.Def_TaoFivePrimes_RHHighDirichletBinning
import Definitions.hex_cd.hex_4e.Def_TaoFivePrimes_RHHighDirichletValues22
import Definitions.hex_13.hex_7d.Def_TaoFivePrimes_RHHighDirichletBins22

theorem TaoFivePrimes.rh_high_height_dirichlet_binning22 :
  RHHighDirichletBinning.bins RHHighDirichletValues22.rows.flatten=
    RHHighDirichletBins22.values.map RHHighDirichletBinning.decode := by sorry
