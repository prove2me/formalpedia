-- Prove2me | solution 1 for CoherenceMaintenanceV2.stationary_diagonal_assumption_free_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:01:30.123088+00:00
-- url     : https://prove2.me/submissions/7bcbc3aa-46fd-4fb7-8586-1aa3388ccd0e

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (pMin pMinDiag kBT_sigma kBT_cDot : Int)
    (hTier1 : pMin ≥ kBT_sigma)
    (hStatSigma : kBT_sigma = kBT_cDot)
    (hStatP : pMinDiag = 0) :
    pMin - pMinDiag ≥ kBT_cDot := by
  omega
