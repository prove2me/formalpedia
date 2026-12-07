-- Prove2me | solution 2 for ThreeSum.WeightedScore.corrections_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:46.008983+00:00
-- url     : https://prove2.me/submissions/e37338d4-05bc-45e1-8a57-601a738a3610

import Definitions.hex_55.hex_fc.Def_Submission_ThreeSum_WeightedModuli
import Definitions.hex_e5.hex_be.Def_Submission_ThreeSum_ModuloCounts
import Definitions.hex_e4.hex_e4.Def_Submission_ThreeSum_WeightedScore
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedScore
open Finset Arithmetic ModuloCounts WeightedModuli
open scoped BigOperators
theorem solution (primes : ℕ → ℕ) (q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) : corrections primes q nA nB nC a b c 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
