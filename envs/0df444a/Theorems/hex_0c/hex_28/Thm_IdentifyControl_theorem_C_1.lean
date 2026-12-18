-- Prove2me | Theorems.hex_0c.hex_28.Thm_IdentifyControl_theorem_C_1
-- name    : IdentifyControl.theorem_C_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:32.522066+00:00
-- url     : https://prove2.me/theorems/0c28c953-22c6-52d7-937f-174d5d90e021
-- title:
--   Theorem C.1 — Forbidden Pairs $s$-$t$-Path Interdiction is $\Sigma^p_2$-complete, also on DAGs with every arc on a valid path
-- statement:
--   Forbidden Pairs $s$-$t$-Path Interdiction — given a digraph $D=(V,E)$, $s,t\in V$, a family $\mathcal F$ of two-element arc sets and $k\in\mathbb N$, is there $S\subseteq E$ with $|S|\le k$ and $P\cap S\neq\emptyset$ for every $s$-$t$-path $P$ containing no pair of $\mathcal F$? — is $\Sigma^p_2$-complete. This holds even when restricted to instances where $D$ is a directed acyclic graph and every arc lies on some valid path.
--
--   Differences from the source:
--   - encoding: Σᵖ₂-complete problem (a 'find' problem where printed) → the published BudgetCoreExchange.Sigma2Complete of the language of codes of yes-instances of the decision version (k in binary); reason: Σᵖ₂-completeness is a property of decision problems; codes as in IdentifyControl.Encoding
--   - reading: 'this holds even when restricted to instances where D is a DAG and every e ∈ E lies on some P ∈ P_F' → Σᵖ₂-hardness of the promise problem: every Σᵖ₂ language reduces in polynomial time by a reduction all of whose outputs satisfy the restriction (Sigma2HardOn); membership follows from that of the full problem; reason: the strongest standard reading, and what the reductions in Appendix C produce
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem C.1, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem C.1** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem C.1, p. 21 (PDF 22)). Forbidden
Pairs `s`-`t` Path Interdiction is `Σᵖ₂`-complete. This holds even when restricted to instances where
`D` is a directed acyclic graph and for every `e ∈ E` there is `P ∈ P_𝓕` with `e ∈ P`.

Forbidden Pairs `s`-`t`-Path Interdiction (p. 21 (PDF 22)): given a digraph `D = (V, E)`, `s, t ∈ V`,
a set `𝓕 ⊆ 2^E` with `|F| = 2` for all `F ∈ 𝓕`, and `k ∈ ℕ`, is there `S ⊆ E` with `|S| ≤ k` and
`P ∩ S ≠ ∅` for all `P ∈ P_𝓕`, where `P_𝓕` is the set of `s`-`t`-paths `P` with `F ∖ P ≠ ∅` for all
`F ∈ 𝓕`?

**Formalization Note** The problem is its decision version, on codes `FPInst.enc` (`𝓕` a list of
pairs of distinct arcs, `k` in binary). Completeness is the published
`BudgetCoreExchange.Sigma2Complete` of the yes-language. "Even when restricted to …" is stated as
hardness of the promise problem (`Sigma2HardOn`): every `Σᵖ₂` language reduces in polynomial time
to the problem by a reduction all of whose outputs are DAG instances in which every arc lies on a
valid path; membership of the restricted problem follows from membership of the full one. -/
theorem theorem_C_1 :
    BudgetCoreExchange.Sigma2Complete
        (yesLang FPInst.enc (fun I : FPInst =>
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            ∀ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P → (S ∩ P).Nonempty)) ∧
      Sigma2HardOn FPInst.enc
        (fun I : FPInst => I.G.toDigraph.IsDAG ∧
          ∀ e, ∃ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P ∧ e ∈ P)
        (fun I : FPInst =>
          ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
            ∀ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P → (S ∩ P).Nonempty) := by sorry

end IdentifyControl
