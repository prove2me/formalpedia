-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.crtProcedure_forward_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T16:50:55.615289+00:00
-- url     : https://prove2.me/submissions/4e85e240-8e54-453b-a052-846ad259c240
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_db.hex_0f.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_crtTransport_forward_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.crt false)) := by
  exact crtTransport_forward_degree_one
