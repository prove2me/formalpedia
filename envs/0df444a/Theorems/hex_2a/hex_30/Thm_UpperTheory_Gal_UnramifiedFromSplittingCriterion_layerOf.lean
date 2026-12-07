-- Prove2me | Theorems.hex_2a.hex_30.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_layerOf
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.layerOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:10.661718+00:00
-- url     : https://prove2.me/theorems/2a303630-394c-56e2-8028-c7aeafda126b
-- title:
--   Unramified From Splitting Criterion: layer Of
-- statement:
--   The Unramified From Splitting Criterion construction uses the layer Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/LayerOf.lean#L10-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/LayerOf.lean#L10-L65

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_a2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionAbelianCompletion
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionSplitPlace
import Definitions.hex_bf.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianOverSubfield
import Definitions.hex_65.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_LayerOf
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

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.layerOf :
    InclOf → IndexComap → LayerOf := by sorry
