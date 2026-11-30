-- Prove2me | Theorems.hex_0d.hex_54.Thm_GlobalTheory_UlCusp_S_smul
-- name    : GlobalTheory.UlCusp.S_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:17:20.297208+00:00
-- url     : https://prove2.me/theorems/0d54b4a6-ff95-5faf-af28-3b7c9025c291
-- title:
--   Ul Cusp: S smul
-- statement:
--   The Ul Cusp construction uses the S smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgClosureOfTower.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAlgClosureOfTower.lean#L126-L128

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaDerivationHahnSeriesLeibnizAddConst
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_70.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgClosureOfTower
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_4b.hex_1c.Thm_GlobalTheory_QFam_HasQ_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.UlCusp
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.UlCusp.S_smul (ε : Ω →+* ℂ) (b : ℚ) {d : ℚ} (hd : 0 < d) (c : Ω) (χ : HahnSeries ℚ Ω) :
    sub ε 1 b d (c • χ) = c • sub ε 1 b d χ := by sorry
