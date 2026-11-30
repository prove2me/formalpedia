-- Prove2me | Theorems.hex_3c.hex_f8.Thm_ChenCapacityTerminals_Exact_Sched_global_min_via_pair_flows
-- name    : ChenCapacityTerminals.Exact.Sched.global_min_via_pair_flows
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:07.026147+00:00
-- url     : https://prove2.me/theorems/3cf86a65-8426-562c-8591-d11fbc58a370
-- title:
--   Global minimum cut from pair flows in $G$ and $G^{\mathrm{rev}}$: the cheaper of $X$ and $V\setminus Y$
-- statement:
--   This is the global step at the end of Section 4: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal. Reversing the second result back and taking the cheaper candidate gives a global minimum cut." Here each rooted run is realized by fixed-pair flows from $r$.
--
--   Let $G$ be a valid loopless directed network on $V$ with a vertex $r$ and at least one other vertex, and let $G^{\mathrm{rev}}$ be its reversal. Then there are vertices $t,s$ and sets $X,Y$ such that:
--   1. $X$ is a minimum $r$-to-$t$ side of $G$ and a rooted optimum of $G$;
--   2. $Y$ is a minimum $r$-to-$s$ side of $G^{\mathrm{rev}}$ and a rooted optimum of $G^{\mathrm{rev}}$;
--   3. the cheaper of $X$ and $V\setminus Y$, measured by $f_G$, is a global minimum cut of $G$.
--
--   **Formalization Note.** The reversal is the mission's `reverseNetwork`, and global optimality is `OptimalGlobal`: a proper nonempty vertex subset of least entering capacity.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, after the proof of Theorem 1.1: 'For a global cut, run the rooted algorithm on G and G^rev with the same arbitrary root ... taking the cheaper candidate gives a global minimum cut.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem global_min_via_pair_flows (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices \ {r}).Nonempty) :
    -- rooted optima of G and of its reversal, each the shore of a single pair flow from r
    ∃ (t s : ℕ) (X Y : Finset ℕ),
      OptimalPair G r t X ∧ OptimalRoot G r X ∧
      OptimalPair (reverseNetwork G) r s Y ∧ OptimalRoot (reverseNetwork G) r Y ∧
      -- the cheaper of X and the complement of Y is a global minimum cut of G
      OptimalGlobal G (if cut G X ≤ cut G (G.vertices \ Y) then X else G.vertices \ Y) := by sorry

end ChenCapacityTerminals.Exact.Sched
