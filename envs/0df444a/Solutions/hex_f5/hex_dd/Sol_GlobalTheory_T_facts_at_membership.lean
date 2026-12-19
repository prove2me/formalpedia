-- Prove2me | solution 1 for GlobalTheory.T.facts_at_membership
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T09:27:39.381757+00:00
-- url     : https://prove2.me/submissions/db96ceaa-2d50-49c8-a78c-6598da7ea2fd

import Mathlib
import Definitions.hex_d2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FactsAtMembership
import Definitions.hex_a4.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultW
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_f5.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FactsAtMembershipStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_NFacts_AtMemFacts_facts_atMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField ReciprocityTheory.Gal GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Fc GlobalTheory.NFacts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PrN → GlobalTheory.NRows.HypothesesX → SerN → GlobalTheory.Published.DepthZeroWild → GlobalTheory.Published.DepthZeroSupport → LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, AtMem hL fun _ _ _ _ w Z _ _ _ nch _ _ => Facts (w.D Z) nch := by
  first | exact @GlobalTheory.NFacts.AtMemFacts.facts_atMem | exact GlobalTheory.NFacts.AtMemFacts.facts_atMem | (intros; apply GlobalTheory.NFacts.AtMemFacts.facts_atMem <;> assumption)
end _root_.GlobalTheory.T
