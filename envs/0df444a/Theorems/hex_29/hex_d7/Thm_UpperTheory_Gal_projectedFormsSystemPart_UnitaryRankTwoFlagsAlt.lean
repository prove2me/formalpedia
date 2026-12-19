-- Prove2me | Theorems.hex_29.hex_d7.Thm_UpperTheory_Gal_projectedFormsSystemPart_UnitaryRankTwoFlagsAlt
-- name    : UpperTheory.Gal.projectedFormsSystemPart.UnitaryRankTwoFlagsAlt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T04:02:10.857694+00:00
-- url     : https://prove2.me/theorems/29d70384-15ab-596d-ad99-1ba9b3bcd713
-- title:
--   projected Forms System Part: Unitary Rank Two Flags Alt
-- statement:
--   The projected Forms System Part construction uses the Unitary Rank Two Flags Alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/UnitaryRankTwoFlags.lean#L36-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/UnitaryRankTwoFlags.lean#L36-L60

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_69.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_LogarithmicNormBounds_LinkedUnitaryEndsOfInputs
import Definitions.hex_d7.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PointTheoremBaseObject
import Definitions.hex_0e.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LevelRelationTwoX
import Definitions.hex_00.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_SymUse
import Definitions.hex_35.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_SdStmt
import Definitions.hex_1a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicPointGalois
import Definitions.hex_f5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_EndPtOf
import Definitions.hex_a2.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ChainRankFourGood
import Definitions.hex_5b.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_IsSeed
import Definitions.hex_55.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_COpenEx
import Definitions.hex_69.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_PrSeedPtOf
import Definitions.hex_e3.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_UnitaryRankTwoFlags
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
noncomputable section
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg
open UpperTheory.V.W UpperTheory.V.Pr UpperTheory.V.J
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart

theorem UpperTheory.Gal.projectedFormsSystemPart.UnitaryRankTwoFlagsAlt (hO : _root_.UpperTheory.Gal.projectedFormsSystemPart.OpenEx2EAlt) (hX : XiEx) (hT : XiTI) (hA : XiArith) (hTan : TanA) (hR : _root_.UpperTheory.Gal.projectedFormsSystemPart.Red2Alt) (hU : _root_.UpperTheory.V.J.UnramifiedEndsStatement) (hE : End)
    (hι : ∀ (l : ℕ) [Fact l.Prime], Nonempty (Qbar l ≃+* ℂ)) : UpperTheory.V.Z.J.LinkedUnlE := by sorry
