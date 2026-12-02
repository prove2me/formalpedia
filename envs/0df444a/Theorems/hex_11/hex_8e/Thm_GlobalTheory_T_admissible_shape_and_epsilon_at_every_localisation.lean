-- Prove2me | Theorems.hex_11.hex_8e.Thm_GlobalTheory_T_admissible_shape_and_epsilon_at_every_localisation
-- name    : GlobalTheory.T.admissible_shape_and_epsilon_at_every_localisation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:17:21.43469+00:00
-- url     : https://prove2.me/theorems/118eeee2-fc7f-5ffb-9782-e853ab217f68
-- title:
--   T: admissible shape and epsilon at every localisation
-- statement:
--   The T construction uses the admissible shape and epsilon at every localisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleShapeAndEpsilonAtEveryLocalisationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleShapeAndEpsilonAtEveryLocalisationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleShapeAndEpsilonAtEveryLocalisation
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_a2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleShapeAndEpsilonAtEveryLocalisationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_shape_and_epsilon_at_every_localisation : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.CyclotomicCompletionAdmissible (D := D) i ∧ TruncatedSeriesCountingIdentities.CyclotomicInertiaImage (D := D) i := by sorry
