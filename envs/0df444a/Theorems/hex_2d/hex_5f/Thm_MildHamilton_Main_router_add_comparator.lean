-- Prove2me | Theorems.hex_2d.hex_5f.Thm_MildHamilton_Main_router_add_comparator
-- name    : MildHamilton.Main.router_add_comparator
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:06.052913+00:00
-- url     : https://prove2.me/theorems/2d5f0594-61b0-505d-aad3-529477dd12b6
-- title:
--   Adding a comparator to a Hamilton router
-- statement:
--   Let $W$ be the vertex set of an $A,B$-Hamilton-router (Definition 4.1) in a directed graph with edge relation $r$. Let $K$ be the vertex set of a comparator with inputs $\{\alpha_1,\alpha_2\}$ and outputs $\{\beta_1,\beta_2\}$, disjoint from $W$, let $a\in A$, and let $\ell$ be an $r$-path from $\beta_1$ to $a$ whose other vertices avoid $W\cup K$. Then
--   $$W\cup K\cup V(\ell)\ \text{ is an }\ \bigl(A\setminus\{a\}\cup\{\alpha_1,\alpha_2\}\bigr),\ \bigl(B\cup\{\beta_2\}\bigr)\text{-Hamilton-router.}$$
--
--   For a prescribed closing matching, the comparator is set so that the input that would close a short cycle through $\beta_2$ is sent to $\beta_1$; the remaining closing matching of $W$ is then obtained by contracting that detour, and the single cycle given by $W$ lifts to a single cycle through all new terminals. Iterating this step builds a Hamilton router of any order from comparators, an alternative to the basic routers of Definition 4.3.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Definitions 4.1 and 4.3, pp. 7-8 (router built from comparators, cf. Proposition 4.4)

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

namespace MildHamilton.Main

/-- Adding a comparator to a Hamilton router: if `W` is an `A, B`-Hamilton-router, `K` is a comparator
with inputs `{α1, α2}` and outputs `{β1, β2}` disjoint from `W`, and `l` is a path from `β1` to a terminal
`a ∈ A` whose other vertices avoid `W ∪ K`, then `W ∪ K ∪ l` is an
`(A − a + α1 + α2), (B + β2)`-Hamilton-router. -/
theorem router_add_comparator {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B K : Finset V)
    (α1 α2 β1 β2 a : V) (hR : IsHamiltonRouter r W A B) (hK : IsComparator r K {α1, α2} {β1, β2})
    (hWK : Disjoint W K) (ha : a ∈ A) (l : List V) (hl : IsRPath r β1 a l)
    (hlint : ∀ x ∈ l, x ≠ β1 → x ≠ a → x ∉ W ∧ x ∉ K) :
    IsHamiltonRouter r (W ∪ K ∪ l.toFinset) (insert α1 (insert α2 (A.erase a))) (insert β2 B) := by
  sorry

end MildHamilton.Main
