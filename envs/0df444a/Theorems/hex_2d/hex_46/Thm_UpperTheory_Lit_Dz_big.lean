-- Prove2me | Theorems.hex_2d.hex_46.Thm_UpperTheory_Lit_Dz_big
-- name    : UpperTheory.Lit.Dz.big
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:52:26.442345+00:00
-- url     : https://prove2.me/theorems/2d4610ab-b3c4-59da-bae0-d6404ef44328
-- title:
--   Dz: big
-- statement:
--   The Dz construction uses the big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DzSwap.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/DzSwap.lean#L19-L21

import Definitions.hex_a3.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DzNarrow
import Definitions.hex_66.hex_36.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DepthZeroInertiaBigOfNarrowBig
import Definitions.hex_9d.hex_18.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_GlobalArtinReciprocity
import Mathlib
import Definitions.hex_11.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_SerLocOfTiesLe
import Definitions.hex_cd.hex_aa.Def_Development_DiscreteGroups_GlobalIrreducibility_ActKEEqSelfLe
import Definitions.hex_a3.hex_70.Def_Development_DiscreteGroups_GlobalIrreducibility_RegularLocalOfDepthZero
import Definitions.hex_27.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodFiberTypesAll
import Definitions.hex_ee.hex_3f.Def_Development_DiscreteGroups_GlobalIrreducibility_TameUniformizerPower
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameUniformizerPowerStatement
import Definitions.hex_d2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelTameCharacterStatement
import Definitions.hex_ce.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularLocalOfDepthZeroStatement
import Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepresentationComponentStatement
import Definitions.hex_ed.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CentralOfTameCoupledStatement
import Definitions.hex_a8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowTruthOfLabelTieStatement
import Definitions.hex_69.hex_b2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DzSwap
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Dz

theorem UpperTheory.Lit.Dz.big (hL : GlobalTheory.Published.LocalLanglandsGL) : DiscreteGroups.sglob.DzType.DepthZeroInertiaBig := by sorry
