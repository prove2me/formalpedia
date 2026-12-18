-- Prove2me | Theorems.hex_11.hex_3a.Thm_IdentifyControl_theorem_4_11
-- name    : IdentifyControl.theorem_4_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:57:43.594494+00:00
-- url     : https://prove2.me/theorems/113a4b02-2626-529b-92eb-67b101847808
-- title:
--   Theorem 4.11 — deciding whether $X^{\mathrm{path}}_{G,s,t}$ has an identifying set of size $\le k$ is $\Sigma^p_2$-complete
-- statement:
--   The following problem is $\Sigma^p_2$-complete: given a digraph $G=(V,E)$, nodes $s,t\in V$ and $k\in\mathbb N$, decide whether there is an identifying set $S$ for $X^{\mathrm{path}}_{G,s,t}$ with $|S|\le k$.
--
--   Differences from the source:
--   - encoding: Σᵖ₂-complete problem (a 'find' problem where printed) → the published BudgetCoreExchange.Sigma2Complete of the language of codes of yes-instances of the decision version (k in binary); reason: Σᵖ₂-completeness is a property of decision problems; codes as in IdentifyControl.Encoding
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 4.11, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 4.11** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 4.11, p. 15 (PDF 16)). The
following problem is `Σᵖ₂`-complete: given a digraph `G = (V, E)`, two nodes `s, t ∈ V` and `k ∈ ℕ`,
decide whether there is an identifying set `S` for `X^path_{G,s,t}` with `|S| ≤ k`.

**Formalization Note** `Σᵖ₂`-completeness is the published `BudgetCoreExchange.Sigma2Complete`
(membership in `Σᵖ₂` and hardness under polynomial-time many-one reductions, `CookPvsNP` model) of
the language of codes `(G, s, t, k)` (`BudgetInst.enc`, `k` in binary) of yes-instances. -/
theorem theorem_4_11 :
    BudgetCoreExchange.Sigma2Complete
      (yesLang BudgetInst.enc (fun I : BudgetInst =>
        ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S)) := by sorry

end IdentifyControl
