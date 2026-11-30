-- Prove2me | Theorems.hex_3f.hex_63.Thm_MildHamilton_Main_router_lemma
-- name    : MildHamilton.Main.router_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:07:46.244888+00:00
-- url     : https://prove2.me/theorems/3f63e59f-5f70-535d-b946-232648e9af0e
-- title:
--   Deterministic Lemma 4.7: a Hamilton router in a reservoir with a good pair and a nearly regular block
-- statement:
--   There is an absolute constant $c>0$ such that the following holds. Let $G$ be a graph on $n$ vertices, $0<\delta\le\frac12$, $k\ge2$, and let $A,B,R_C,R_U,R_V$ be vertex sets with $|A|=|B|=k$, $A,B$ disjoint from each other and from $R=R_C\cup R_U\cup R_V$, and $R_C$ disjoint from $R_U\cup R_V$. Suppose that
--   1. $(R_U,R_V)$ is a good pair with parameters $D_U>0,\delta$, $|R_U|\ge2$ and $4|R_U|\le n$;
--   2. every $x\in R_C$ has $\frac34D_C\le d_G(x,R_C)\le\frac54D_C$, where $D_C\ge134$, and $k\le |R_C|/(100\log|R_C|)$;
--   3. every $v\in R_U\cup R_V$ satisfies $d_G(v,A\cup B\cup R_C)\cdot\log n\le c\,\delta^2D_U$.
--
--   Then there is a set $W$ with $W\subseteq A\cup B\cup R$ that is the vertex set of an $A,B$-Hamilton-router in $G$.
--
--   This is the deterministic core of Lemma 4.7 (pp. 10-11) once the random reservoir has been split into $R_C,R_U,R_V$: short even cycles in $G[R_C]$ (Lemma 4.6) are turned into comparators (Lemma 4.5) and joined, together with the terminals, by vertex-disjoint paths through the cut-dense bipartite graph $G[R_U,R_V]$ (Lemma 3.1).
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Lemma 4.7 and its proof, pp. 10-11

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

namespace MildHamilton.Main

open Classical in
/-- Deterministic form of Lemma 4.7: if `RU, RV` form a good pair (cut-dense, nearly regular), `G[RC]` is
nearly `DC`-regular with `DC ≥ 134` and `|RC| ≥ 100 k log |RC|`, and every reservoir vertex has few
neighbours among the terminals `A ∪ B` and `RC`, then `G[A ∪ B ∪ RC ∪ RU ∪ RV]` contains an
`A, B`-Hamilton-router. -/
theorem router_lemma :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (RC RU RV A B : Finset V) (k : ℕ) (DU DC δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → 2 ≤ k → A.card = k → B.card = k →
      Disjoint A B → Disjoint (A ∪ B) (RC ∪ RU ∪ RV) → Disjoint RC (RU ∪ RV) →
      GoodPair G RU RV DU δ → 0 < DU → 2 ≤ RU.card →
      134 ≤ DC → (∀ x ∈ RC, 3 / 4 * DC ≤ (nbrCount G x RC : ℝ) ∧ (nbrCount G x RC : ℝ) ≤ 5 / 4 * DC) →
      (k : ℝ) ≤ RC.card / (100 * Real.log RC.card) →
      4 * RU.card ≤ Fintype.card V →
      (∀ v ∈ RU ∪ RV, (nbrCount G v (A ∪ B ∪ RC) : ℝ) * Real.log (Fintype.card V) ≤ c * δ ^ 2 * DU) →
      ∃ W : Finset V, W ⊆ A ∪ B ∪ RC ∪ RU ∪ RV ∧ IsHamiltonRouter G.Adj W A B := by sorry

end MildHamilton.Main
