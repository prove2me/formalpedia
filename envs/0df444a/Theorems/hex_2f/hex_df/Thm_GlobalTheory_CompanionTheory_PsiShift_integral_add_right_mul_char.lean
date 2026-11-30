-- Prove2me | Theorems.hex_2f.hex_df.Thm_GlobalTheory_CompanionTheory_PsiShift_integral_add_right_mul_char
-- name    : GlobalTheory.CompanionTheory.PsiShift.integral_add_right_mul_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:47.141868+00:00
-- url     : https://prove2.me/theorems/2fdf2680-efe8-4bc6-82cc-70a6b7a4281b
-- title:
--   Psi Shift: integral add right mul char
-- statement:
--   The Psi Shift construction uses the integral add right mul char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralAddRightMulChar.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralAddRightMulChar.lean#L7-L20

import Mathlib
import Definitions.hex_30.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralAddRightMulChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiShift

theorem GlobalTheory.CompanionTheory.PsiShift.integral_add_right_mul_char {K : Type*} [AddCommGroup K] [MeasurableSpace K]
    [MeasurableAdd K] (μ : Measure K) [μ.IsAddRightInvariant] (ψ : AddChar K Circle)
    (f : K → ℂ) (x : K) :
    ∫ y, f (y + x) * (ψ (-y) : ℂ) ∂μ = (ψ x : ℂ) * ∫ y, f y * (ψ (-y) : ℂ) ∂μ := by sorry
