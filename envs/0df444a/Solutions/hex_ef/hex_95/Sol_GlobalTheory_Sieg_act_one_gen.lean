-- Prove2me | solution 1 for GlobalTheory.Sieg.act_one_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:46:03.113296+00:00
-- url     : https://prove2.me/submissions/6441d154-4caf-4453-ba55-1df67208b2e3

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_37.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularLawOfSAndT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg
namespace GlobalTheory.Sieg
theorem _root_.solution (x : Fin 2 → ℚ) : act x 1 = x := by
  funext i
  fin_cases i <;> simp [act, Fin.sum_univ_two]
end GlobalTheory.Sieg
