-- Prove2me | Theorems.hex_3d.hex_8a.Thm_GlobalTheory_NFacts_AtMemFacts_oneField_of_nAt
-- name    : GlobalTheory.NFacts.AtMemFacts.oneField_of_nAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:09:29.328611+00:00
-- url     : https://prove2.me/theorems/3d8ae643-d9f6-5bc2-a350-659b987c540b
-- title:
--   At Mem Facts: one Field of n At
-- statement:
--   The At Mem Facts construction uses the one Field of n At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FactsAtMembership.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FactsAtMembership.lean#L26-L33

import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultW
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_ff.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InputsJumpsAtMem
import Definitions.hex_e0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FullConclusionOfInputsStatement
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BuiltLaws
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriplesGood
import Definitions.hex_3f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameTwistAt
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFiniteTypesAllStatement
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLarge
import Definitions.hex_d2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FactsAtMembership
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField ReciprocityTheory.Gal GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Fc GlobalTheory.NFacts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NFacts GlobalTheory.NFacts.AtMemFacts

theorem GlobalTheory.NFacts.AtMemFacts.oneField_of_nAt {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} {cf : Formalism.L2.Host.CharFrame D} {C : NChoice D} {tp : Formalism.L2.Host.TupTied D cf C}
    (a : NAt hL D cf C tp) : GlobalTheory.HeightCounting.SameTw.OneField D C := by sorry
