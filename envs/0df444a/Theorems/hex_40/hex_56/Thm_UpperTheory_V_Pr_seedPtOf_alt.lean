-- Prove2me | Theorems.hex_40.hex_56.Thm_UpperTheory_V_Pr_seedPtOf_alt
-- name    : UpperTheory.V.Pr.seedPtOf_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:17:51.617885+00:00
-- url     : https://prove2.me/theorems/40560823-44f0-54c2-b34a-0afb2553eef0
-- title:
--   Pr: seed Pt Of alt
-- statement:
--   The Pr construction uses the seed Pt Of alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/PrSeedPtOf.lean#L255-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/PrSeedPtOf.lean#L255-L258

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SeedPtOf
import Definitions.hex_b2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PrConc
import Definitions.hex_5b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_IsSeed
import Definitions.hex_d7.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PointTheoremBaseObject
import Definitions.hex_9e.hex_9f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOneOfNear
import Definitions.hex_69.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PrSeedPtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr
open Polynomial
open scoped Matrix
set_option linter.overlappingInstances false

theorem UpperTheory.V.Pr.seedPtOf_alt :
    GlobalTheory.Published.GlobalArtinReciprocity → _root_.UpperTheory.V.Pr.SeedPtOfAlt := by sorry
