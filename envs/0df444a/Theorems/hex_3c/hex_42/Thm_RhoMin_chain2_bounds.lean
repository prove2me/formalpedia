-- Prove2me | Theorems.hex_3c.hex_42.Thm_RhoMin_chain2_bounds
-- name    : RhoMin.chain2_bounds
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:50:27.485429+00:00
-- url     : https://prove2.me/theorems/3c4235e4-cdce-4f12-8a61-07d1ec6f0d35
-- title:
--   Recurrences for a chain of two gadgets
-- statement:
--   Positions are natural numbers and a permutation is given by its value function $f : \mathbb N \to \mathbb N$. The digraph $D_f$ on $\mathbb N$ has an arc $u \to v$ when $|u - v| = 1$ and $u$ is even (a P-edge leaving its even end), or when $|f(u) - f(v)| = 1$ and $u$ is odd (a V-edge leaving its odd end). A **path** is a sequence of distinct positions in which each step is an arc.
--
--   For a set $S$ of positions with corners $c, w$: $R$ **bounds the paths** of $S$ if every path inside $S$ has at most $R$ vertices; $L$ **bounds the corner paths** if every path inside $S$ with an end at $c$ or at $w$ has at most $L$ vertices; $M$ **bounds the corner pairs** if any two vertex-disjoint paths inside $S$, the first with an end at $c$ and the second with an end at $w$, have at most $M$ vertices in total.
--
--   Let $f$ have, on the positions $q, \dots, n'-1$, the values of the chain $\mathrm{Ch}(\tau_a, \tau_b; \varepsilon)$ of two gadgets with interiors of sizes $a$ and $b$, placed at offset $q$. Suppose $R$, $L$, $M$ bound the paths, the corner paths and the corner pairs of both interior blocks in $D_f$. Then, for the whole chain $\{q, \dots, n'-1\}$ with corners $q$ and $q + a + b + 6$:
--
--   $$
--   \max(R,\; M + 1,\; 2L + 9) \text{ bounds the paths}, \qquad L + 7 \text{ bounds the corner paths}, \qquad 2L + 11 \text{ bounds the corner pairs}.
--   $$
--
--   This is the form of the recurrences that the recursive construction uses: $L$ grows by an additive constant per level.
--
--   **Formalization Note** The constants appear unevaluated as $2 \cdot 2 + 2L + 5$, $2 \cdot 2 + L + 3$ and $2 \cdot 2 + 2L + 7$. The three conclusions are stated together for either value of $\varepsilon$; the second corner $q + a + b + 6$ is the appended point when $\varepsilon = 1$.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 10, Corollary 6.2

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Inv
open RhoMin

theorem RhoMin.chain2_bounds {f : ℕ → ℕ} {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool} {R L M n' cK : ℕ}
    (hF : Fits f (cp2 q a ga b gb eps))
    (Ha : Bnd f (Finset.Ico (q + 2) (q + 2 + a)) (q + 2) (q + 2 + a - 1) R L M)
    (Hb : Bnd f (Finset.Ico (q + (a + 3) + 2) (q + (a + 3) + 2 + b)) (q + (a + 3) + 2)
      (q + (a + 3) + 2 + b - 1) R L M)
    (hn' : n' = q + (a + 3) + (b + 3) + (if eps then 1 else 0)) (hcK : cK = q + (a + 3) + (b + 3)) :
    Bnd f (Finset.Ico q n') q cK (max (max R (M + 1)) (2 * 2 + 2 * L + 5)) (2 * 2 + L + 3)
      (2 * 2 + 2 * L + 7) := by sorry
