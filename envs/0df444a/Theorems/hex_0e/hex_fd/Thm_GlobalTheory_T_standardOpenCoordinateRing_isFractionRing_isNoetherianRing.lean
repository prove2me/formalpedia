-- Prove2me | Theorems.hex_0e.hex_fd.Thm_GlobalTheory_T_standardOpenCoordinateRing_isFractionRing_isNoetherianRing
-- name    : GlobalTheory.T.standardOpenCoordinateRing_isFractionRing_isNoetherianRing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:56:01.498788+00:00
-- url     : https://prove2.me/theorems/0efd4744-499f-5c53-b83e-e2f162ccf81c
-- title:
--   T: standard Open Coordinate Ring is Fraction Ring is Noetherian Ring
-- statement:
--   The T construction uses the standard Open Coordinate Ring is Fraction Ring is Noetherian Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardOpenCoordinateRingIsFractionRingIsNoetheStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardOpenCoordinateRingIsFractionRingIsNoetheStatement.lean#L7-L8

import Mathlib
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoethe
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standardOpenCoordinateRing_isFractionRing_isNoetherianRing : ∀ (k : Type) [Field k] (F : Type) [Field F] [Algebra k F] (d : ℕ) (x : Fin (d + 1) → F), IsPd k x → ∀ I : Finset (Fin (d + 1)), I.Nonempty → IsFractionRing (rA k x I) F ∧ IsNoetherianRing (rA k x I) := by sorry
