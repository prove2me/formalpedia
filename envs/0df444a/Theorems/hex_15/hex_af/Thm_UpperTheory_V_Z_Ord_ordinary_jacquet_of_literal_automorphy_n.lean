-- Prove2me | Theorems.hex_15.hex_af.Thm_UpperTheory_V_Z_Ord_ordinary_jacquet_of_literal_automorphy_n
-- name    : UpperTheory.V.Z.Ord.ordinary_jacquet_of_literal_automorphy_n
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:24:54.45607+00:00
-- url     : https://prove2.me/theorems/15af8d01-006b-5d99-b402-c325e93c25b8
-- title:
--   Ord: ordinary jacquet of literal automorphy n
-- statement:
--   The Ord construction uses the ordinary jacquet of literal automorphy n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/OrdOrdJac.lean#L16-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/OrdOrdJac.lean#L16-L126

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_78.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_OrdinaryJacquetModules_OrdJac
import Definitions.hex_57.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_LitAut
import Definitions.hex_3d.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_OrdOrdJac
import Theorems.hex_81.hex_12.Thm_Formalism_MainNotions_Pf14_num
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_AnArc_exists_form
import Theorems.hex_e5.hex_41.Thm_GlobalTheory_ArcIdentity_exists_form
import Theorems.hex_b6.hex_36.Thm_GlobalTheory_CM_SelfDualDatum_exists_form
import Theorems.hex_d7.hex_6b.Thm_GlobalTheory_GeoGraft_Keeps_num
import Theorems.hex_a2.hex_f4.Thm_GlobalTheory_HalfCoinv_exists_form
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_PeriodPoint_exists_form
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_PowerAdjoint_exists_form
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_PullbackValuation_exists_form
import Theorems.hex_bb.hex_88.Thm_GlobalTheory_SharpObj_exists_form
import Theorems.hex_a7.hex_61.Thm_GlobalTheory_SimilarTranspose_exists_form
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_ThetaComplement_exists_form
import Theorems.hex_26.hex_8c.Thm_GlobalTheory_ThetaMeanSquareForm_exists_form
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_VolHeckeCompare_exists_form
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_ZH_PerpTorus_exists_form
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d1.hex_4d.Thm_UpperTheory_MUQ_num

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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne
open GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC GlobalTheory.PRep UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl Resid LamObj UniversalOrdinaryDeterminantRing Pair)
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z UpperTheory.V.Z.Ord

theorem UpperTheory.V.Z.Ord.ordinary_jacquet_of_literal_automorphy_n :
    _root_.GlobalTheory.Mem.LiteralAutomorphy.LiteratureRankNHypothesis → OrdJac := by sorry
