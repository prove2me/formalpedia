-- Prove2me | Theorems.hex_31.hex_25.Thm_GlobalTheory_exists_ne_zero_comb_mem_ker
-- name    : GlobalTheory.exists_ne_zero_comb_mem_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T01:02:41.62347+00:00
-- url     : https://prove2.me/theorems/3125d6ab-2817-47f6-b6e7-da310fa34d84
-- title:
--   Global Theory: exists ne zero comb mem ker
-- statement:
--   The Global Theory construction uses the exists ne zero comb mem ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroLinearCombinationMemCommonKernel.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroLinearCombinationMemCommonKernel.lean#L8-L38

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_16.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroLinearCombinationMemCommonKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Nef
open GlobalTheory

theorem GlobalTheory.exists_ne_zero_comb_mem_ker :
    ∀ (k F ι : Type) [Field k] [Field F] [Algebra k F] (n m : ℕ) (f : Fin m → F),
  LinearIndependent k f → ∀ (S : Finset ι) (N : ι → ℕ) (ψ : ∀ v, (Fin n → F) →ₗ[k] (Fin (N v) → k)),
    ∑ v ∈ S, N v < n * m → ∃ c : Fin n → Fin m → k, (fun i => ∑ j, c i j • f j) ≠ 0 ∧
      ∀ v ∈ S, ψ v (fun i => ∑ j, c i j • f j) = 0 := by sorry
