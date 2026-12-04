-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.crtTransport_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T17:08:49.335785+00:00
-- url     : https://prove2.me/submissions/beabbe2d-fb55-41b6-a1de-e2826b65e322
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_a5.hex_f3.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_crtProfile_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.crt true)) := by
  exact crtProfile_inverse_degree_one
