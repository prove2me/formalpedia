-- Prove2me | Theorems.hex_02.hex_a0.Thm_LefebvreLemmas_graph_reiman_c4_free
-- name    : LefebvreLemmas.graph_reiman_c4_free
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:43.033215+00:00
-- url     : https://prove2.me/theorems/02a0e673-504e-5f9e-b9c4-48cb765f5e07
-- title:
--   Reiman c4 free
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices in which any two distinct vertices have at most one common neighbour (no $4$-cycle). Then
--   $$\sum_{v} \deg(v)\,(\deg(v) - 1) \le n(n-1), \qquad 4e^2 \le n\,\big(2e + n(n-1)\big),$$
--   where $e = |E(G)|$; equivalently $e \le \frac{n}{4}\big(1 + \sqrt{4n-3}\big)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   I. Reiman, Über ein Problem von K. Zarankiewicz, Acta Math. Acad. Sci. Hungar. 9 (1958), 269-273.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Reiman's counting bound for `C₄`-free graphs.** If any two distinct vertices of a finite
simple graph on `n` vertices have at most one common neighbour, then
`∑_v deg v (deg v − 1) ≤ n (n − 1)` (cherries are counted by their pair of ends), and the number
`e` of edges satisfies `4e² ≤ n (2e + n (n − 1))`, i.e. `e ≤ (n/4)(1 + √(4n − 3))`. -/
theorem graph_reiman_c4_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : ∀ u w, u ≠ w → (G.neighborFinset u ∩ G.neighborFinset w).card ≤ 1) :
    ∑ v, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) ∧
      4 * G.edgeFinset.card ^ 2
        ≤ Fintype.card V * (2 * G.edgeFinset.card + Fintype.card V * (Fintype.card V - 1)) := by
  sorry

end LefebvreLemmas
