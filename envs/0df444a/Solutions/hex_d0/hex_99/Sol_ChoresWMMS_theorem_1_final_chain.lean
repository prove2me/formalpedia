-- Prove2me | solution 1 for ChoresWMMS.theorem_1_final_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:22:25.891172+00:00
-- url     : https://prove2.me/submissions/acdae8ed-ee76-49cd-a2ce-d22868ae0433

import Theorems.hex_ca.hex_c8.Thm_ChoresWMMS_claim_10
import Theorems.hex_91.hex_2e.Thm_ChoresWMMS_claim_9_consequence
import Theorems.hex_42.hex_81.Thm_ChoresWMMS_round_weights_property_1

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) (B : N → M → N)
    (hB : ∀ i, IsWMMSDefining (roundWeights I) i (B i)) (α : ℝ) (hα : 1 ≤ α)
    (A : M ⊕ (N × N) → N) (i : N)
    (h : (addWMMSCompensation (roundWeights I) B).cost i (bundle A i) ≤
      2 * α * WMMS (addWMMSCompensation (roundWeights I) B) i) :
    (roundWeights I).cost i (univ.filter fun e => A (Sum.inl e) = i) ≤
        2 * α * WMMS (roundWeights I) i ∧
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤ 4 * α * WMMS I i := by
  have hV := (round_weights_property_1 I hI).1
  have h1 := claim_10 (roundWeights I) hV B hB (2 * α) (by linarith) A i h
  refine ⟨h1, ?_⟩
  have h2 := ((claim_9_consequence I hI (2 * α) (by linarith)).2.1) i _ h1
  linarith
