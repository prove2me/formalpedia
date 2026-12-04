-- Prove2me | Theorems.hex_0d.hex_67.Thm_GlobalTheory_Katz_frobRing_eq
-- name    : GlobalTheory.Katz.frobRing_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:43.211083+00:00
-- url     : https://prove2.me/theorems/0d673ea8-4fd0-5024-ada6-444bb63a24bc
-- title:
--   Katz: frob Ring eq
-- statement:
--   The Katz construction uses the frob Ring eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L54-L55

import Mathlib
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' k'' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]
  [Field k''] [CharP k'' p]

theorem GlobalTheory.Katz.frobRing_eq (h : (p : k) = 0) : frobRing h = frobenius k p := by sorry
