-- Prove2me | Theorems.hex_07.hex_2f.Thm_GlobalTheory_TameSmoothing_modEq_scale_tame
-- name    : GlobalTheory.TameSmoothing.modEq_scale_tame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:15.129616+00:00
-- url     : https://prove2.me/theorems/072fa3dd-26cf-4a19-a78d-50be1279a9ec
-- title:
--   Tame Smoothing: mod Eq scale tame
-- statement:
--   The Tame Smoothing construction uses the mod Eq scale tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetEqFourPieceTRaw.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetEqFourPieceTRaw.lean#L15-L22

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
import Definitions.hex_36.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetEqFourPieceTRaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
open GlobalTheory GlobalTheory.TameSmoothing
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.TameSmoothing.modEq_scale_tame {N q : ℕ} [NeZero q] (e : ℤ) (y : ZMod q) (s : ℤ) :
    e * ((N : ℤ) * y.val + (q : ℤ) * s) ≡ (N : ℤ) * ((e : ZMod q) * y).val + (q : ℤ) * (e * s)
      [ZMOD ((N * q : ℕ) : ℤ)] := by sorry
