-- Prove2me | Theorems.hex_2a.hex_f0.Thm_GlobalTheory_T_ratFiniteAdeles_split_awayFromPrime_padic
-- name    : GlobalTheory.T.ratFiniteAdeles_split_awayFromPrime_padic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:16.97548+00:00
-- url     : https://prove2.me/theorems/2af00d5c-6bc4-5bb5-8bc8-1a671ccc83c5
-- title:
--   T: rat Finite Adeles split away From Prime padic
-- statement:
--   The T construction uses the rat Finite Adeles split away From Prime padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadicStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatFiniteAdelesSplitAwayFromPrimePadicStatement.lean#L7-L8

import Mathlib
import Definitions.hex_98.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadic
import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ratFiniteAdeles_split_awayFromPrime_padic : ∀ (p : ℕ) [Fact p.Prime], ∃ π : FiniteAdeleRing ℤ ℚ →ₐ[ℚ] ℚ_[p], Continuous π ∧ Function.Bijective (fun a => (GlobalTheory.LKTrip.AfP.restr p a, π a)) := by sorry
