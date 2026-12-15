-- Prove2me | Theorems.hex_3e.hex_c3.Thm_Young_Hybrid_youngBound_all_of_prim
-- name    : Young.Hybrid.youngBound_all_of_prim
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:06.850497+00:00
-- url     : https://prove2.me/theorems/3ec3e9c9-e8c3-581f-9345-506ab9558819
-- title:
--   Delta is at most a sum of primitive Deltas over divisors of k
-- statement:
--   **$\Delta (Q, k, T, N) \le  \sum _{j \mid  k} \Delta _prim(Q, j, T, N)$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Reduction`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Reduction.lean#L124-L140

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory Real
open Young
open Young.Hybrid

theorem Young.Hybrid.youngBound_all_of_prim {Q T N : ℝ} {k : ℕ} (hk : k ≠ 0) {D : ℕ → ℝ}
    (hD : ∀ j ∈ k.divisors, 0 ≤ D j) (h : ∀ j ∈ k.divisors, YoungBound primΘ Q j T N (D j)) :
    YoungBound allΘ Q k T N (∑ j ∈ k.divisors, D j) := by sorry
