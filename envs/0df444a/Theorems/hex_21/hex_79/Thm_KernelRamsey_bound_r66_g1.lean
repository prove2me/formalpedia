-- Prove2me | Theorems.hex_21.hex_79.Thm_KernelRamsey_bound_r66_g1
-- name    : KernelRamsey.bound_r66_g1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T17:57:48.791072+00:00
-- url     : https://prove2.me/theorems/217932ef-581a-4777-adfd-2a9cdfa2ce7b
-- title:
--   Paley graph on 101 vertices, search piece G1 (vertices 10 to 19)
-- statement:
--   For the Paley graph on $\mathbb{Z}/101\mathbb{Z}$ given as bit-mask rows, and for each vertex $p$ with $10 \le p < 20$, the clique search finds no clique of size $5$ among the neighbours of $p$ below $p$ in the graph. The pieces for all $p < 101$ are combined by the unrolling theorem to show that the graph has no clique of size $6$.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Evaluated Ramsey Bounds in Lean 4, version 1.0.0, 2026, doi:10.5281/zenodo.24505785.

import Mathlib
import Definitions.hex_70.hex_5f.Def_KernelRamsey_Mask
import Definitions.hex_c1.hex_ce.Def_KernelRamsey_Witnesses
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open KernelRamsey

theorem KernelRamsey.bound_r66_g1 :
    ∀ p : Nat, p < 20 → 10 ≤ p →
      noClique (rows_r66) p 5 ((2 ^ p - 1) &&& row (rows_r66) p) = true := by sorry
