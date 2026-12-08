-- Prove2me | Theorems.hex_42.hex_90.Thm_GlobalTheory_T_cmFamilyFunctionals_detect_lowCoefficients
-- name    : GlobalTheory.T.cmFamilyFunctionals_detect_lowCoefficients
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:51:42.077235+00:00
-- url     : https://prove2.me/theorems/4290fd0b-2242-54c8-ae7d-d3dc984506c0
-- title:
--   T: cm Family Functionals detect low Coefficients
-- statement:
--   The T construction uses the cm Family Functionals detect low Coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmFamilyFunctionalsDetectLowCoefficientsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmFamilyFunctionalsDetectLowCoefficientsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_44.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficientsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmFamilyFunctionals_detect_lowCoefficients : Known → ∀ (D : D7) (T : Core D) (h : LawsCore T) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), GlobalTheory.RunIn.GamAt T → InR D j → j < D.R.m → 3 ≤ D.R.r → 0 < Tt → 0 < cc → DetectQ h j ka CR Tt cc := by sorry
