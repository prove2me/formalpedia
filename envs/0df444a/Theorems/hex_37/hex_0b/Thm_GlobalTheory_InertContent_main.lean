-- Prove2me | Theorems.hex_37.hex_0b.Thm_GlobalTheory_InertContent_main
-- name    : GlobalTheory.InertContent.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:05:11.548405+00:00
-- url     : https://prove2.me/theorems/370b41b6-c73a-5281-92e8-f6f08a0d69fa
-- title:
--   Inert Content: main
-- statement:
--   The Inert Content construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L183-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L183-L263

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_62.hex_25.Thm_GlobalTheory_BasicFlow_main
import Theorems.hex_e0.hex_7a.Thm_GlobalTheory_CayleyCapelli_main
import Theorems.hex_84.hex_e2.Thm_GlobalTheory_DetPairingBound_main
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_DetPowPairing_main
import Theorems.hex_b2.hex_26.Thm_GlobalTheory_DiagBlock_main
import Theorems.hex_6c.hex_b6.Thm_GlobalTheory_FlowProgrammeFacts_main
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_FlowProgramme_main
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_FlowScaling_main
import Theorems.hex_fe.hex_bf.Thm_GlobalTheory_LevelsOrbits_main
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_MainTerm_main
import Theorems.hex_59.hex_23.Thm_GlobalTheory_MinorGerm_main
import Theorems.hex_ab.hex_cf.Thm_GlobalTheory_OddBlock_BinomialValue_main
import Theorems.hex_34.hex_58.Thm_GlobalTheory_OddBlock_ExpBinomial_main
import Theorems.hex_01.hex_78.Thm_GlobalTheory_OddBlock_ExpShift_main
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_OddBlock_WindowValuationBound_main
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_OrbitPlan_main
import Theorems.hex_1d.hex_ab.Thm_GlobalTheory_UnitCase_main
import Theorems.hex_fd.hex_ba.Thm_GlobalTheory_WeightFrobenius_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent

theorem GlobalTheory.InertContent.main : InertBd := by sorry
