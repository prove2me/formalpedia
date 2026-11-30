-- Prove2me | Theorems.hex_33.hex_e9.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_zpow_congr_of_pow_eq_one
-- name    : GlobalTheory.KummerEisensteinGalois.Smoothing.zpow_congr_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:42.709545+00:00
-- url     : https://prove2.me/theorems/33e9e3c6-4371-41f0-b0a1-bf408fbbc86a
-- title:
--   Smoothing: zpow congr of pow eq one
-- statement:
--   The Smoothing construction uses the zpow congr of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean#L14-L22

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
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
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.Smoothing.zpow_congr_of_pow_eq_one {ζ : K} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1) {a b : ℤ}
    (h : a ≡ b [ZMOD M]) : ζ ^ a = ζ ^ b := by sorry
