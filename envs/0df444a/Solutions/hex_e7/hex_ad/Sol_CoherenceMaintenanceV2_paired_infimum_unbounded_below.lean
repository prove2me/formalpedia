-- Prove2me | solution 1 for CoherenceMaintenanceV2.paired_infimum_unbounded_below
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:12:46.576639+00:00
-- url     : https://prove2.me/submissions/340c412c-edc7-42b6-9726-0c1a377e9a42

import Definitions.hex_9e.hex_ac.Def_CoherenceMaintenanceV2_8RZAPN

open CoherenceMaintenanceV2

theorem solution
    (pS M : Int) :
    ∃ pDiag : Int, pDiag ≥ 0 ∧ pS - pDiag < M := by
  refine ⟨max 0 (pS - M + 1), by omega, by omega⟩
