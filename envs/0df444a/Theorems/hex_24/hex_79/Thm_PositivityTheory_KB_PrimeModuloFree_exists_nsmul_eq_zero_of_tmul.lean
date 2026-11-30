-- Prove2me | Theorems.hex_24.hex_79.Thm_PositivityTheory_KB_PrimeModuloFree_exists_nsmul_eq_zero_of_tmul
-- name    : PositivityTheory.KB.PrimeModuloFree.exists_nsmul_eq_zero_of_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:13.495575+00:00
-- url     : https://prove2.me/theorems/2479b28d-3a88-4ac7-a91a-6bd0d4dd98bb
-- title:
--   Prime Modulo Free: exists nsmul eq zero of tmul
-- statement:
--   The Prime Modulo Free construction uses the exists nsmul eq zero of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/ExistsNsmulEqZeroOfTmul.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/TensorPrimeModuli/ExistsNsmulEqZeroOfTmul.lean#L7-L32

import Mathlib
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_ExistsNsmulEqZeroOfTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.PrimeModuloFree

theorem PositivityTheory.KB.PrimeModuloFree.exists_nsmul_eq_zero_of_tmul {A : Type*} [AddCommGroup A] [Module ℤ A] (a : A)
    (h : (1 : ℝ) ⊗ₜ[ℤ] a = 0) : ∃ r : ℕ, r ≠ 0 ∧ r • a = 0 := by sorry
