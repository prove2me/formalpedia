-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.bd_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:12.452477+00:00
-- url     : https://prove2.me/submissions/b85f8a37-9113-4b88-84bc-9de6b987900e

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Finset
namespace UpperTheory.Zero.LLC.CharacterSumPairs
private theorem pf7 : Nat.primeFactors 7 = {7} := by norm_num [Nat.primeFactors, Nat.primeFactorsList]
end UpperTheory.Zero.LLC.CharacterSumPairs
end

set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (g : ℕ) : bd g 7 = g - 1 := by simp [bd, pf7]
end UpperTheory.Zero.LLC.CharacterSumPairs
