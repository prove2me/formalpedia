-- Prove2me | Theorems.hex_20.hex_69.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_satSplit
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.satSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:25.183976+00:00
-- url     : https://prove2.me/theorems/20693776-1fbc-5b89-9bd4-dc2c0b30fe84
-- title:
--   Unramified From Splitting Criterion: sat Split
-- statement:
--   The Unramified From Splitting Criterion construction uses the sat Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/SatSplit.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/SatSplit.lean#L14-L26

import Mathlib
import Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
import Definitions.hex_93.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_QuadraticCharTwistOfExistsOfInfinity
import Definitions.hex_90.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ValuationLeOneOfInteger
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepSatakeIffLocalComponentSatakeStatement
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_f4.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_SatSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.satSplit : SatSplit := by sorry
