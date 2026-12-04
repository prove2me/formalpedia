-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.walshProfile_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T17:54:28.45625+00:00
-- url     : https://prove2.me/submissions/1cef7a42-8e13-4333-b467-17afaee8ee0d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_19.hex_98.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshBuild_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.walsh true)) := by
  exact walshBuild_inverse_degree_one
