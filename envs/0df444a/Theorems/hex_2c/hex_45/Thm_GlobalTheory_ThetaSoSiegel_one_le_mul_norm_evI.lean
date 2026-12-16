-- Prove2me | Theorems.hex_2c.hex_45.Thm_GlobalTheory_ThetaSoSiegel_one_le_mul_norm_evI
-- name    : GlobalTheory.ThetaSoSiegel.one_le_mul_norm_evI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:22:13.398265+00:00
-- url     : https://prove2.me/theorems/2c458bb8-7d57-5006-a26e-0b2183366278
-- title:
--   Theta So Siegel: one le mul norm ev I
-- statement:
--   The Theta So Siegel construction uses the one le mul norm ev I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetWittFrameCovering.lean#L66-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetWittFrameCovering.lean#L66-L96

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ed.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCompactBound
import Definitions.hex_0c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameDarbouxCoordinatesStatement
import Definitions.hex_c2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusActionModelCoordinatesStatement
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzThetaDistributionSumNeZero
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsGoodModelStatement
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectiveSchwartzStatement
import Definitions.hex_54.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenSchwartzSurjectiveStatement
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameUOfIsWittFrame
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCovering
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaSoSiegel

theorem GlobalTheory.ThetaSoSiegel.one_le_mul_norm_evI {F : Type} [Field F] [NumberField F] (m : ℕ) (ξ : F) (hξ : ξ ≠ 0) (hm : 1 ≤ m)
    (hint : IsIntegral ℤ ((m : F) * ξ)) : 1 ≤ (m : ℝ) * ‖evI F (algebraMap F (AF F) ξ)‖ := by sorry
