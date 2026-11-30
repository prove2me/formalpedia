-- Prove2me | Theorems.hex_2f.hex_02.Thm_GlobalTheory_schwartzJet_injective
-- name    : GlobalTheory.schwartzJet_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:35:12.309687+00:00
-- url     : https://prove2.me/theorems/2f0241c0-c555-4c49-83b0-ed0d10a3fdd4
-- title:
--   Global Theory: schwartz Jet injective
-- statement:
--   The Global Theory construction uses the schwartz Jet injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L78-L85

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.schwartzJet_injective (K N : ℕ) : Function.Injective (schwartzJet (V := V) K N) := by sorry
