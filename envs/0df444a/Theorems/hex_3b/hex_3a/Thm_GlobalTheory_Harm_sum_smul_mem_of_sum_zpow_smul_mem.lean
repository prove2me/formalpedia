-- Prove2me | Theorems.hex_3b.hex_3a.Thm_GlobalTheory_Harm_sum_smul_mem_of_sum_zpow_smul_mem
-- name    : GlobalTheory.Harm.sum_smul_mem_of_sum_zpow_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:08.407727+00:00
-- url     : https://prove2.me/theorems/3b3aeca8-0e0d-4318-a79a-7db29313331c
-- title:
--   Harm: sum smul mem of sum zpow smul mem
-- statement:
--   The Harm construction uses the sum smul mem of sum zpow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L28-L45

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.Harm.sum_smul_mem_of_sum_zpow_smul_mem (W : Submodule K V) (S : Finset ι) (e : ι → ℤ) (v : ι → V)
    (h : ∀ u : K, u ≠ 0 → ∑ i ∈ S, u ^ e i • v i ∈ W) (f : ℤ → K) :
    ∑ i ∈ S, f (e i) • v i ∈ W := by sorry
