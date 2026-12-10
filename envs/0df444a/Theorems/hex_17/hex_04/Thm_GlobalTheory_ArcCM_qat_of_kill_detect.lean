-- Prove2me | Theorems.hex_17.hex_04.Thm_GlobalTheory_ArcCM_qat_of_kill_detect
-- name    : GlobalTheory.ArcCM.qat_of_kill_detect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:47:57.349365+00:00
-- url     : https://prove2.me/theorems/17048abb-c374-5069-a530-73b9af2b2b02
-- title:
--   Arc CM: qat of kill detect
-- statement:
--   The Arc CM construction uses the qat of kill detect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QuotientBoundOfKillDetectConstantRoom.lean#L51-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QuotientBoundOfKillDetectConstantRoom.lean#L51-L87

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_f5.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecConj
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QbridgeOfNumGood
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspForStatement
import Definitions.hex_77.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QuotientBoundOfKillDetectConstantRoom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM

theorem GlobalTheory.ArcCM.qat_of_kill_detect : Known → ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ) (large₂ : SizeData₂ D) (Ck Ch Ah C₀ A₀ Cd Ad : ℝ), GlobalTheory.RunIn.GamAt T → InR D j → j < D.R.m → Formalism.MainNotions.Gaps.EtaleWeightGaps.LatAt (recB h) j ka → KillQ h j ka CR Tt cc → DetectQ h j ka CR Tt cc → 1 ≤ zBase large₂ → 0 ≤ C₀ → 0 ≤ Cd → RoomAt large₂ j ka CR Tt cc C₀ A₀ → Real.log (Module.finrank T.Q.c.F ((recB h).Cusp j ka) : ℝ) ≤ WeightFamilies.PPv D large₂ Cd Ad * ka.size → Formalism.MainNotions.Gaps.EtaleWeightGaps.QAt large₂ (recB h) j ka CR Ck Ch Ah (Ch + 3 * C₀ + Cd) (max Ah (max A₀ Ad)) Tt cc := by sorry
