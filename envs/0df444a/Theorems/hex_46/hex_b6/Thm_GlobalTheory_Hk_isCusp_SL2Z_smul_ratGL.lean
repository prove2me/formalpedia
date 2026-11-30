-- Prove2me | Theorems.hex_46.hex_b6.Thm_GlobalTheory_Hk_isCusp_SL2Z_smul_ratGL
-- name    : GlobalTheory.Hk.isCusp_SL2Z_smul_ratGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:04:46.714199+00:00
-- url     : https://prove2.me/theorems/46b6eab1-1825-4af3-8ac1-53faaea7f15a
-- title:
--   Hk: is Cusp SL2 Z smul rat GL
-- statement:
--   The Hk construction uses the is Cusp SL2 Z smul rat GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashRatIsBoundedAtGamma1InterGamma0Level.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashRatIsBoundedAtGamma1InterGamma0Level.lean#L13-L18

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_6f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashRatIsBoundedAtGamma1InterGamma0Level
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.isCusp_SL2Z_smul_ratGL (g : GL (Fin 2) ℚ) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    IsCusp (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • c) 𝒮ℒ := by sorry
