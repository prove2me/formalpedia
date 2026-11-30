-- Prove2me | Theorems.hex_1b.hex_57.Thm_GlobalTheory_SmoothRiesz_surjective_of_injective
-- name    : GlobalTheory.SmoothRiesz.surjective_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:07.81883+00:00
-- url     : https://prove2.me/theorems/1b571f2a-9075-5ace-b960-d431f49bda41
-- title:
--   Smooth Riesz: surjective of injective
-- statement:
--   The Smooth Riesz construction uses the surjective of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleUnitaryConjugateDual.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleUnitaryConjugateDual.lean#L9-L26

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryConjugateDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep
open GlobalTheory GlobalTheory.SmoothRiesz

theorem GlobalTheory.SmoothRiesz.surjective_of_injective {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (T : F →ₛₗ[starRingEnd ℂ] Module.Dual ℂ F) (hT : ∀ x, T x = 0 → x = 0) : Function.Surjective T := by sorry
