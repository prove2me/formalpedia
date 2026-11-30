-- Prove2me | Theorems.hex_2e.hex_b9.Thm_MSTCuts2027_Parallel_Impl_assign_spec
-- name    : MSTCuts2027.Parallel.Impl.assign_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:57.654248+00:00
-- url     : https://prove2.me/theorems/2eb96953-722e-4ac9-b509-7f9da056310d
-- title:
--   DACAssignMincut for a whole block, concurrently over $x\in A$
-- statement:
--   Let $F$ be a symmetric real cut function and let the vertex array list disjoint blocks $A$ and $B\neq\emptyset$. Suppose the pairs of distinct vertices of $B$ satisfy the invariant of Appendix D (symmetric pointers to mincuts in slots of pairs of $B$, values $\lambda_1$), and for each $x\in A$ the complete tree $T(x)$ towards $B$ is stored and the pair of $x$ and its root entry satisfies the invariant with slots in $B\cup\{x\}$. Then DACAssignMincut$(A,B)$ halts, and afterwards every pair $(x,y)\in A\times B$ satisfies the invariant with slots in $B\cup\{x\}$. It writes only the table entries and real cells of pairs $(x,e)$, $(e,x)$ with $x\in A$, $e\in B$; it reads only cell $0$, the vertex array, the trees of $A$, and table entries and real cells of pairs in $A\times B$ and $B\times B$; and
--
--   $$\text{work}\le c\,(|A|\,|B|+1),\qquad \text{depth}\le c\,(\lceil\log_2|B|\rceil+1).$$
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, DACAssignMincut (printed p. 22); Lemma 13; Lemma 14(5); Appendix E item 2 (printed p. 24)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem assign_spec : ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ) (P : Oracle ℝ n)
    (σ : Store ℝ) (la lb : ℕ) (LA LB : List (Fin n)),
    IsSymmetricCutFunction F →
    IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
    Good F σ LB.toFinset →
    (∀ x ∈ LA, IsRecursionTree σ.mem x lb LB ∧
      ∀ a : Fin n, σ.mem (treeAddr n x lb (Nat.clog 2 LB.length) 0) = ((a : ℕ) : ℤ) →
        GoodEntry F σ (insert x LB.toFinset) x a) →
    ∃ o, Halts (machine P) algorithms Prog.pAssign
        [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
      (∀ x ∈ LA, ∀ y ∈ LB, GoodEntry F o.store (insert x LB.toFinset) x y) ∧
      (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ assignCells n x LB.toFinset) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
        ℓ ∈ tableCells n LA.toFinset LB.toFinset ∨ ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨
        ℓ ∈ lamCells n LA.toFinset LB.toFinset ∨ ℓ ∈ lamCells n LB.toFinset LB.toFinset) ∧
      o.work ≤ c * (LA.length * LB.length + 1) ∧ o.depth ≤ c * (Nat.clog 2 LB.length + 1) := by sorry

end MSTCuts2027.Parallel.Impl
