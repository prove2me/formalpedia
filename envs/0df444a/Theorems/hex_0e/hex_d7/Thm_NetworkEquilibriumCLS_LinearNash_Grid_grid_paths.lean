-- Prove2me | Theorems.hex_0e.hex_d7.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_paths
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.grid_paths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:43:44.034444+00:00
-- url     : https://prove2.me/theorems/0ed72d0a-3549-5f2c-87f9-912286d1143e
-- title:
--   Noncanonical paths of the grid network are dominated
-- statement:
--   Let $\mathcal N(G)$ be the grid congestion network of a coordination game with $N\ge1$ players, with row gap $D$, canonical constant $T$, label weights $W_r$ and $L=2N$ labels. For an edge $e$ let $\kappa(e)$ be its guaranteed cost to an original player: $h_\rho$ on a horizontal edge of row $\rho$, the coefficient on source and destination edges, and $0$ otherwise. Then every simple path $P$ from $s_i$ to $t_i$ of an original player $i$ is either one of the two canonical paths $P_{2i},P_{2i+1}$ (as an edge set), or, for its entry label $r\in\{2i,2i+1\}$,
--   $$\sum_{e\in P}\kappa(e)\ \ge\ T+L-W_r+D .$$
--
--   Since the canonical path $P_r$ has guaranteed cost exactly $T+L-W_r$ and its remaining congestion costs are below $D$, every noncanonical path is strictly dominated. This is the claim 'every noncanonical path has cost at least $T+D+W-W_r$' of the source.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; p.15: 'We will now argue that any noncanonical path is strictly dominated' and the H(r,c) argument

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.grid_paths :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (i : Fin N) (es : List (Fin (Grid.gridNet G).edges)),
      IsPath (Grid.gridNet G) (Grid.origPlayer G i) es →
      es.toFinset = Grid.canonSet G (2 * i.val) ∨ es.toFinset = Grid.canonSet G (2 * i.val + 1) ∨
      ∃ b : ℕ, b < 2 ∧
        (Grid.Tc N : ℚ) + Grid.L N - Grid.Wr G (2 * i.val + b) + Grid.Dc N ≤
          ∑ e ∈ es.toFinset, Grid.baseCost G e.val := by sorry
