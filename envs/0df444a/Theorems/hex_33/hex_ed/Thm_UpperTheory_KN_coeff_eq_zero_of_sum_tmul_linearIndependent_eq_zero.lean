-- Prove2me | Theorems.hex_33.hex_ed.Thm_UpperTheory_KN_coeff_eq_zero_of_sum_tmul_linearIndependent_eq_zero
-- name    : UpperTheory.KN.coeff_eq_zero_of_sum_tmul_linearIndependent_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:26.633902+00:00
-- url     : https://prove2.me/theorems/33ed2b3a-3960-50ff-9fdf-b4c4934742f7
-- title:
--   KN: coeff eq zero of sum tmul linear Independent eq zero
-- statement:
--   The KN construction uses the coeff eq zero of sum tmul linear Independent eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CoeffEqZeroOfSumTmulLinearIndependentEqZero.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/CoeffEqZeroOfSumTmulLinearIndependentEqZero.lean#L5-L20

import Mathlib
import Definitions.hex_25.hex_ca.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CoeffEqZeroOfSumTmulLinearIndependentEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct

theorem UpperTheory.KN.coeff_eq_zero_of_sum_tmul_linearIndependent_eq_zero :
    ∀ (K V C ι : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup C] [Module K C] [Fintype ι] (v : ι → V), LinearIndependent K v → ∀ c : ι → C, ∑ i, v i ⊗ₜ[K] c i = 0 → ∀ i, c i = 0 := by sorry
