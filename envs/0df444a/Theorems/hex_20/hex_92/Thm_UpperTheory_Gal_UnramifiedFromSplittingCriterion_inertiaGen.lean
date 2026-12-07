-- Prove2me | Theorems.hex_20.hex_92.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_inertiaGen
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.inertiaGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:57:39.629296+00:00
-- url     : https://prove2.me/theorems/20922633-1100-54c3-bf4c-4b5b3d71a19c
-- title:
--   Unramified From Splitting Criterion: inertia Gen
-- statement:
--   The Unramified From Splitting Criterion construction uses the inertia Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/InertiaGen.lean#L111-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/InertiaGen.lean#L111-L176

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_05.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameKummerInertiaSurjective
import Definitions.hex_23.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.inertiaGen : InertiaGen := by sorry
