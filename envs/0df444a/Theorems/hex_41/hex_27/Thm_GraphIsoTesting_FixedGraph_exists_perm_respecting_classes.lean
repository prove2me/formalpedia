-- Prove2me | Theorems.hex_41.hex_27.Thm_GraphIsoTesting_FixedGraph_exists_perm_respecting_classes
-- name    : GraphIsoTesting.FixedGraph.exists_perm_respecting_classes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:36:25.345124+00:00
-- url     : https://prove2.me/theorems/41276534-e461-5138-aa2f-df2edf611731
-- title:
--   Extending a partial class-respecting alignment to a bijection
-- statement:
--   Let $V$ be a finite set and let $c_1,c_2:V\to C$ be two class labellings with the same class sizes:
--   $$|c_1^{-1}(c)|=|c_2^{-1}(c)|\qquad\text{for every } c\in C.$$
--   Then every permutation $\pi$ of $V$ can be modified into a permutation $\mu$ that sends each vertex of $c_1$-class $c$ to a vertex of $c_2$-class $c$, i.e. $c_2(\mu(v))=c_1(v)$ for all $v$, and agrees with $\pi$ at every vertex $v$ where $\pi$ already respects the classes ($c_2(\pi(v))=c_1(v)\Rightarrow \mu(v)=\pi(v)$).
--
--   This is the bijection-surgery step in the repair arguments (Claims 3.4 and 3.5): only the vertices whose class is not respected are re-routed, which keeps the number of changed images, and hence the number of new edge mismatches, under control.
-- source:
--   Amit Dror, A Linear Lower Bound on Testing Graph Isomorphism in the Bounded-Degree Model, STOC 2027 submission #130, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/130.pdf, pp. 13-14, proofs of Claims 3.4 and 3.5 (the step 'we obtain a role-preserving bijection that differs from pi only on S'); also used for the padding of Remark 3.7

import Mathlib
import Definitions.hex_87.hex_66.Def_GraphIsoTesting_FixedGraph_GraphModel

namespace GraphIsoTesting.FixedGraph

theorem exists_perm_respecting_classes {V C : Type} [Fintype V] [DecidableEq C]
    (c₁ c₂ : V → C)
    (hcard : ∀ c : C, (Finset.univ.filter fun v => c₁ v = c).card =
      (Finset.univ.filter fun v => c₂ v = c).card)
    (π : Equiv.Perm V) :
    ∃ μ : Equiv.Perm V, (∀ v, c₂ (μ v) = c₁ v) ∧
      ∀ v, c₂ (π v) = c₁ v → μ v = π v := by sorry

end GraphIsoTesting.FixedGraph
