-- Prove2me | Theorems.hex_41.hex_bc.Thm_GlobalTheory_ZeroDetect_sum_trunc_conv
-- name    : GlobalTheory.ZeroDetect.sum_trunc_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:49.041481+00:00
-- url     : https://prove2.me/theorems/41bc04b9-1d98-4fd2-be8b-4a3d5a9df920
-- title:
--   Zero Detect: sum trunc conv
-- statement:
--   The Zero Detect construction uses the sum trunc conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumTruncConv.lean#L9-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumTruncConv.lean#L9-L51

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory

theorem GlobalTheory.ZeroDetect.sum_trunc_conv (a f : ℕ → ℂ)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (D X : ℕ) :
    ∑ n ∈ Finset.Ioc 0 X, (∑ d ∈ n.divisors.filter (fun d => d ≤ D), a d) * f n
      = ∑ d ∈ Finset.Icc 1 D, a d * f d * ∑ m ∈ Finset.Icc 1 (X / d), f m := by sorry
