-- Prove2me | solution 1 for GlobalTheory.RefSum.refW_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:43:59.062779+00:00
-- url     : https://prove2.me/submissions/e943644a-47b8-4306-b97e-97f3b93d599f

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_93.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceCoreOfSumPointStatement
import Definitions.hex_8e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfSizeStatement
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceThetaOfCoreStatement
import Definitions.hex_30.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfThetaStatement
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfDeepGood
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a8.hex_19.Thm_GlobalTheory_T_reference_core_of_sum_point
import Theorems.hex_ea.hex_88.Thm_GlobalTheory_T_reference_theta_of_core
import Theorems.hex_20.hex_d7.Thm_GlobalTheory_T_reference_weight_of_theta
import Theorems.hex_fd.hex_5f.Thm_GlobalTheory_T_sum_point_of_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefSum
namespace GlobalTheory.RefSum
theorem _root_.solution : Hypotheses2 → DeepGood → Size → FlatDeg → RefW :=
  fun hP _ hS hF => GlobalTheory.T.reference_weight_of_theta hP hS hF (GlobalTheory.T.reference_theta_of_core hS (GlobalTheory.T.reference_core_of_sum_point hS (GlobalTheory.T.sum_point_of_size hS)))
end GlobalTheory.RefSum
