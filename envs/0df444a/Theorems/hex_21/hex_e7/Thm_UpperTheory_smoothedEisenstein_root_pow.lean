-- Prove2me | Theorems.hex_21.hex_e7.Thm_UpperTheory_smoothedEisenstein_root_pow
-- name    : UpperTheory.smoothedEisenstein_root_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:25:10.939002+00:00
-- url     : https://prove2.me/theorems/21e75d59-5156-578c-936b-2bc1a5b0b21a
-- title:
--   Upper Theory: smoothed Eisenstein root pow
-- statement:
--   The Upper Theory construction uses the smoothed Eisenstein root pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/SmoothedEisensteinRootPow.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/SmoothedEisensteinRootPow.lean#L13-L18

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_08.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_SmoothedEisensteinRootPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L

theorem UpperTheory.smoothedEisenstein_root_pow :
    ∀ {K : Type} [Field K] [CharZero K] (c : ℤ) (j M : ℕ) (ζ : K) (a₁ a₂ : ℤ) (β : ℕ), ζ ≠ 0 → smF c j M (ζ ^ β) a₁ a₂ = smF c j M ζ a₁ ((β : ℤ) * a₂) := by sorry
