-- Prove2me | Theorems.hex_47.hex_72.Thm_GlobalTheory_CobExactProof_cobExact
-- name    : GlobalTheory.CobExactProof.cobExact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:34:01.524164+00:00
-- url     : https://prove2.me/theorems/47726069-44d3-5718-82c6-20b4345feb91
-- title:
--   Cob Exact Proof: cob Exact
-- statement:
--   The Cob Exact Proof construction uses the cob Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogCoordinatesExponentIsCoboundary.lean#L19-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogCoordinatesExponentIsCoboundary.lean#L19-L113

import Mathlib
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_d3.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Joints
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_3c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogCoordinatesExponentIsCoboundary
import Theorems.hex_31.hex_ad.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_map_cob
import Theorems.hex_44.hex_27.Thm_Formalism_L2_Th1_B_Map_map_cob
import Theorems.hex_6f.hex_10.Thm_GlobalTheory_CurveDictionary_lgF_eq_logF
import Theorems.hex_27.hex_1b.Thm_GlobalTheory_CurveDictionary_map_cob
import Theorems.hex_fb.hex_fe.Thm_P2M_GlobalTheory_CurveDictionary_cc_lgF__58ac811d7bca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CobExactProof
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D
open Formalism.MainNotions.GL3Theta (G1)
open Formalism.L2.G.Pend (k0ToC wToC LTIso beLT epOf BeRat)
open Formalism.InvariantFactorPaths.G7 (cob lgF IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.KerInert.BeCob (eLT vLT psiLT)
open GlobalTheory.CurveDictionary (map_cob lgF_eq_logF cc_lgF')

theorem GlobalTheory.CobExactProof.cobExact : Formalism.L2.KerInert.BeCob.CobExact := by sorry
