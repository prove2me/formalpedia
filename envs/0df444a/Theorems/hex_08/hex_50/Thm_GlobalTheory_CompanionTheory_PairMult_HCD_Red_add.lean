-- Prove2me | Theorems.hex_08.hex_50.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_Red_add
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.Red.add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:48:15.410799+00:00
-- url     : https://prove2.me/theorems/085004de-4c87-5cf1-8d02-5ae0338fec82
-- title:
--   Red: add
-- statement:
--   The Red construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L325-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L325-L332

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {lev : Fin n → ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.Red.add {a a' : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (h : Red lev a) (h' : Red lev a') :
    Red lev (a + a') := by sorry
