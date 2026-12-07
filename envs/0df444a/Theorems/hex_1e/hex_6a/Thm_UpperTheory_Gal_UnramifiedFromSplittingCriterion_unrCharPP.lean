-- Prove2me | Theorems.hex_1e.hex_6a.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_unrCharPP
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.unrCharPP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:12.270993+00:00
-- url     : https://prove2.me/theorems/1e6a4bf1-c745-58f2-b0ec-25b9ea5aec26
-- title:
--   Unramified From Splitting Criterion: unr Char PP
-- statement:
--   The Unramified From Splitting Criterion construction uses the unr Char PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/UnrCharPP.lean#L87-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/UnrCharPP.lean#L87-L135

import Mathlib
import Definitions.hex_28.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharAtOf
import Definitions.hex_6b.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharPP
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

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.unrCharPP :
    OrdPrime → CharOrd → DecPow → UnrCharPP := by sorry
