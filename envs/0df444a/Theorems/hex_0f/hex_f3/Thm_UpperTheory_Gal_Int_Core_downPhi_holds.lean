-- Prove2me | Theorems.hex_0f.hex_f3.Thm_UpperTheory_Gal_Int_Core_downPhi_holds
-- name    : UpperTheory.Gal.Int.Core.downPhi_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:06:58.099192+00:00
-- url     : https://prove2.me/theorems/0ff33a81-2a54-5588-b170-ac8e32040995
-- title:
--   Core: down Phi holds
-- statement:
--   The Core construction uses the down Phi holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CrystallineDescent/DownPhi.lean#L13-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/CrystallineDescent/DownPhi.lean#L13-L47

import Mathlib
import Definitions.hex_1f.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_PatchOneAlt
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusAllOfGood
import Definitions.hex_8d.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_DownPhi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RealGal
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.V.Af.Bc (res)
open GlobalTheory.GLq GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.AboveL
open UpperTheory.Gal.Int.Core
open GlobalTheory.RoadU GlobalTheory.RoadU.PhiDescent

theorem UpperTheory.Gal.Int.Core.downPhi_holds : SphDown .phi := by sorry
