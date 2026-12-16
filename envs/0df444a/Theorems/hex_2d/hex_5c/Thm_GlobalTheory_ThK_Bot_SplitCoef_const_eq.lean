-- Prove2me | Theorems.hex_2d.hex_5c.Thm_GlobalTheory_ThK_Bot_SplitCoef_const_eq
-- name    : GlobalTheory.ThK.Bot.SplitCoef.const_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:39:37.654804+00:00
-- url     : https://prove2.me/theorems/2d5c7c52-1acc-5ece-b4fa-bdc1aa56bebd
-- title:
--   Split Coef: const eq
-- statement:
--   The Split Coef construction uses the const eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDoublingZetaValue.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalDoublingZetaValue.lean#L58-L73

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocalStatement
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGLStatement
import Definitions.hex_49.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingIntegralUnramifiedStatement
import Definitions.hex_d4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupportStatement
import Definitions.hex_48.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumLatticeIndicatorStatement
import Definitions.hex_0d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingZetaValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_54.hex_22.Thm_GlobalTheory_SigmaConj_OdeSer_const_eq
import Theorems.hex_cd.hex_35.Thm_GlobalTheory_UnitaryTheta_Constant_const_eq
import Theorems.hex_fe.hex_46.Thm_PI_MultFromLatWork_const_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.SplitCoef

theorem GlobalTheory.ThK.Bot.SplitCoef.const_eq {z : ℂ} (hz : ‖z‖ = 1) {q : ℝ} (hq : 0 < q) (δ : ℝ) (S P A : ℤ) (h : S - 2 * P = -A) :
    (z ^ S * ((q ^ (δ * (S : ℝ)) : ℝ) : ℂ)) / (z ^ P * ((q ^ (δ * (P : ℝ)) : ℝ) : ℂ)) *
      starRingEnd ℂ (z ^ P * ((q ^ (δ * (P : ℝ)) : ℝ) : ℂ))⁻¹ = z ^ S * ((q ^ (-δ * (A : ℝ)) : ℝ) : ℂ) := by sorry
