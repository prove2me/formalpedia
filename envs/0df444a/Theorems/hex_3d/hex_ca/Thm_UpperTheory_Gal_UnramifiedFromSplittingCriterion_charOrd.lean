-- Prove2me | Theorems.hex_3d.hex_ca.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_charOrd
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.charOrd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:13.283199+00:00
-- url     : https://prove2.me/theorems/3dca9d6a-60a8-59bf-8ab8-cb3b0280d78e
-- title:
--   Unramified From Splitting Criterion: char Ord
-- statement:
--   The Unramified From Splitting Criterion construction uses the char Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/CharOrd.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/CharOrd.lean#L11-L42

import Mathlib
import Definitions.hex_28.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharAtOf
import Definitions.hex_95.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInjectiveCharacter
import Definitions.hex_04.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_CharOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.charOrd : CharOrd := by sorry
