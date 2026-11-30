-- Prove2me | Theorems.hex_2c.hex_54.Thm_P2M_GlobalTheory_HeightTwo_map_rescale__c474a4739c01
-- name    : P2M_GlobalTheory_HeightTwo_map_rescale__c474a4739c01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:18.783437+00:00
-- url     : https://prove2.me/theorems/2c54d10b-ea1e-507f-9791-12f49aba916a
-- title:
--   P2 M Global Theory Height Two map rescale  c474a4739c01: P2 M Global Theory Height Two map rescale  c474a4739c01
-- statement:
--   The P2 M Global Theory Height Two map rescale  c474a4739c01 construction uses the P2 M Global Theory Height Two map rescale  c474a4739c01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FormalGroupHeightLeTwoGoodReduction.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FormalGroupHeightLeTwoGoodReduction.lean#L91-L94

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_37.hex_34.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CurveIntegerMultiplicationSeries
import Definitions.hex_1d.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_USideB
import Definitions.hex_df.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLeStatement
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProductStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPIntegralOfMulIntegralGoodReductionStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormWeierstrassPSubEqOneOfGood
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HeightTwo
open Formalism.L2.Th1.F Formalism.L2.Th1.F.Taylor Formalism.L2.Th1.C Formalism.L2.Th1.C.USideB Formalism.L2.Th1.C.WeierstrassCurveSeries
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_HeightTwo_map_rescale__c474a4739c01 {K' : Type} [Field K'] (φ : K →+* K') (p : K⟦X⟧) (c : K) :
    PowerSeries.map φ (rescale c p) = rescale (φ c) (PowerSeries.map φ p) := by sorry

alias «GlobalTheory».«HeightTwo».«map_rescale'» := P2M_GlobalTheory_HeightTwo_map_rescale__c474a4739c01
