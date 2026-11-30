-- Prove2me | Theorems.hex_24.hex_38.Thm_MildHamilton_Main_chain_hamiltonian
-- name    : MildHamilton.Main.chain_hamiltonian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:06.158322+00:00
-- url     : https://prove2.me/theorems/24384b09-153f-5a52-878b-83e1752594d8
-- title:
--   Router plus perfect matchings between consecutive layers gives a Hamilton cycle
-- statement:
--   Let $G$ be a graph on $n\ge3$ vertices and let $W$ be the vertex set of an $A,B$-Hamilton-router in $G$. Let $B=L_0,L_1,\dots,L_t,L_{t+1}=A$ be pairwise disjoint sets such that $L_1,\dots,L_t$ partition $V(G)\setminus W$, and suppose that for each $0\le i\le t$ there is a bijection $f_i:L_i\to L_{i+1}$ with $v f_i(v)\in E(G)$ for all $v\in L_i$. Then $G$ is Hamiltonian.
--
--   Following the matchings from each $b\in B$ gives $|A|=|B|$ vertex-disjoint paths from $B$ to $A$ whose interiors partition $V(G)\setminus W$; together with the router this is the situation of Proposition 4.2, which yields a Hamilton cycle. This is the final step of the proof of Theorem 1.3 (p. 13).
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Proposition 4.2 (p. 7) and the end of the proof of Theorem 1.3 (p. 13)

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

namespace MildHamilton.Main

/-- Proposition 4.2 with the path forest given by perfect matchings between consecutive layers
`B = Lay 0, Lay 1, …, Lay t, Lay (t+1) = A`: if the layers `1, …, t` partition `V \ W` and `W` is an
`A, B`-Hamilton-router of `G`, then `G` is Hamiltonian. -/
theorem chain_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W A B : Finset V) (hR : IsHamiltonRouter G.Adj W A B) (t : ℕ)
    (Lay : ℕ → Finset V) (h0 : Lay 0 = B) (hlast : Lay (t + 1) = A)
    (hdisj : ∀ i j, i ≤ t + 1 → j ≤ t + 1 → i ≠ j → Disjoint (Lay i) (Lay j))
    (hcover : ∀ v, v ∉ W ↔ ∃ i, 1 ≤ i ∧ i ≤ t ∧ v ∈ Lay i)
    (f : ∀ i, ↥(Lay i) → ↥(Lay (i + 1))) (hf : ∀ i ≤ t, Function.Bijective (f i))
    (hadj : ∀ i ≤ t, ∀ x : ↥(Lay i), G.Adj (x : V) (f i x : V)) (h3 : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by sorry

end MildHamilton.Main
