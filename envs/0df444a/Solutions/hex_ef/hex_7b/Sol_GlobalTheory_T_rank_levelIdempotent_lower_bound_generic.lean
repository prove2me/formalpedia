-- Prove2me | solution 1 for GlobalTheory.T.rank_levelIdempotent_lower_bound_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:09.227666+00:00
-- url     : https://prove2.me/submissions/a16a219a-01d6-4391-abed-34262d6bc42e

import Mathlib
import Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelIdempotentLowerBoundGeneric
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelIdempotentLowerBoundGenericStatement
import Theorems.hex_57.hex_77.Thm_GlobalTheory_BadShare_rk_lev_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : Representation ℂ (GG g N) M), IsGeneric ρ → ∀ L : Lev g N, (1 - 1 / (g : ℝ)) * (g : ℝ) ^ (if L.sharp = true then L.k else 0) ≤ (rk ρ L.e : ℝ) := by
  first | exact @GlobalTheory.BadShare.rk_lev_lower | exact GlobalTheory.BadShare.rk_lev_lower | (intros; apply GlobalTheory.BadShare.rk_lev_lower <;> assumption)
end _root_.GlobalTheory.T
