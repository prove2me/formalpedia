-- Prove2me | Theorems.hex_0b.hex_94.Thm_GlobalTheory_ThK_re_conj_mul_pos_of_near
-- name    : GlobalTheory.ThK.re_conj_mul_pos_of_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:28:45.342839+00:00
-- url     : https://prove2.me/theorems/0b941b50-4aa5-5b17-9c93-31a31985676e
-- title:
--   Th K: re conj mul pos of near
-- statement:
--   The Th K construction uses the re conj mul pos of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferOfPlaneConfig.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferOfPlaneConfig.lean#L20-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegralStatement
import Definitions.hex_60.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousKernelIntegralProdStatement
import Definitions.hex_60.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralUnfoldStatement
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralFoldStatement
import Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompareStatement
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralEqualStatement
import Definitions.hex_88.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferOfPlaneConfig
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.re_conj_mul_pos_of_near {c w : ℂ} (hc : 0 < ‖c‖) (h : ‖w - c‖ < ‖c‖ / 2) : 0 < (starRingEnd ℂ c * w).re := by sorry
