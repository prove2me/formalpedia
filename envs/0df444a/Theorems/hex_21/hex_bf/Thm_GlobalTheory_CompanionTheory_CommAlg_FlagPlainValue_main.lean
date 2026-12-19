-- Prove2me | Theorems.hex_21.hex_bf.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagPlainValue_main
-- name    : GlobalTheory.CompanionTheory.CommAlg.FlagPlainValue.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T04:00:50.919826+00:00
-- url     : https://prove2.me/theorems/21bff259-5b02-5f66-af7b-ab14b6bb780e
-- title:
--   Flag Plain Value: main
-- statement:
--   The Flag Plain Value construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FlagPlainValueIndependent.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FlagPlainValueIndependent.lean#L11-L12

import Mathlib
import Definitions.hex_70.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagIndependenceStatement
import Definitions.hex_99.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagPlainValueIndep
import Definitions.hex_fc.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagPairIff
import Definitions.hex_b0.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivSupportFibre
import Definitions.hex_40.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagPlainValueIndependent
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagIndependence_main
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomSectionsLoc_main_de3e7704d2b0
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_GeometryOfNumbersTheory_SimplexSum_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.FlagPlainValue
open GroundTheory.Heights₂.Heights.NumbersDVR

theorem GlobalTheory.CompanionTheory.CommAlg.FlagPlainValue.main : GroundTheory.Heights₂.Heights.NumbersDVR.FlagPlainValueIndependence.Statement := by sorry
