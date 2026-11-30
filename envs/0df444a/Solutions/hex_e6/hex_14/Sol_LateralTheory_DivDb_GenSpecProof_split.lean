-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:45.817142+00:00
-- url     : https://prove2.me/submissions/1660e573-2f33-48c3-9040-5738b88fed74

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution {p : Fin n → Mat C N} (hp : Sys p) (O : Finset (Fin n)) (v : Fin N → C)
    (hs : ∀ k, k ∉ O → p k *ᵥ v = 0) (M : Mat C N) : M *ᵥ v = ∑ k ∈ O, (M * p k) *ᵥ v := by
  have h1 : M *ᵥ v = ∑ k, (M * p k) *ᵥ v := by
    conv_lhs => rw [← mul_one M, ← hp.1.complete, Finset.mul_sum]
    rw [Matrix.sum_mulVec]
  rw [h1, ← Finset.sum_subset (subset_univ O)]
  intro k _ hk; rw [← mulVec_mulVec, hs k hk, mulVec_zero]
end LateralTheory.DivDb.GenSpecProof
