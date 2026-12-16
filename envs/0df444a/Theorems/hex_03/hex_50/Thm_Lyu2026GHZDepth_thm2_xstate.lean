-- Prove2me | Theorems.hex_03.hex_50.Thm_Lyu2026GHZDepth_thm2_xstate
-- name    : Lyu2026GHZDepth.thm2_xstate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:46.335802+00:00
-- url     : https://prove2.me/theorems/03508954-e5ca-58af-b5ee-13d174c61c1c
-- title:
--   Theorem 2: k-producibility of single-coherence X states
-- statement:
--   For N >= 2 and 1 <= k < N, a positive semidefinite trace-one single-coherence X state sigma is k-producible exactly when there are weights c_pi >= 0 and tilts s_pi on the k-partitions with sum c_pi = |sigma(0^N,1^N)| and sum_pi c_pi mu_pi(z) <= sigma(z,z) for every string z.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Theorem 2

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

open Classical ComplexOrder in
theorem thm2_xstate {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ) :
    IsKProducible k σ ↔
      ∃ (c : QPartition N → ℝ) (s : QPartition N → Finset (Fin N) → ℝ),
        (∀ π, 0 ≤ c π) ∧
        ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π = ‖σ (zeroStr N) (oneStr N)‖ ∧
        ∀ z : Str N,
          ∑ π ∈ univ.filter (fun π => IsKPartition k π), c π * muTilt π (s π) z ≤ (σ z z).re := by
  sorry

end Lyu2026GHZDepth
