-- Prove2me | Theorems.hex_3b.hex_99.Thm_GlobalTheory_CompanionTheory_HoloFamily_exp_mul_le_add
-- name    : GlobalTheory.CompanionTheory.HoloFamily.exp_mul_le_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:39.523606+00:00
-- url     : https://prove2.me/theorems/3b991af9-5ebd-47ed-9616-b740205fd570
-- title:
--   Holo Family: exp mul le add
-- statement:
--   The Holo Family construction uses the exp mul le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L15-L25

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HoloFamily

theorem GlobalTheory.CompanionTheory.HoloFamily.exp_mul_le_add (a b t y : ℝ) (ha : a ≤ t) (hb : t ≤ b) :
    Real.exp (t * y) ≤ Real.exp (a * y) + Real.exp (b * y) := by sorry
