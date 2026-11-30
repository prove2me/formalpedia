-- Prove2me | Theorems.hex_20.hex_04.Thm_AgnosticTNS_Aux_S5_corollary_5_6
-- name    : AgnosticTNS.Aux.S5.corollary_5_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:25:48.636555+00:00
-- url     : https://prove2.me/theorems/2004e04c-20a0-51f4-aea9-aa4ec15120c1
-- title:
--   Corollary 5.6: learning complexity is bounded by contraction complexity
-- statement:
--   Let $G=(V,E)$ be a connected graph on $n\ge2$ vertices, let $d\ge2$ be the local dimension and $\chi\ge1$ the bond dimension. Let $\mathrm{cc}(G)$ be the contraction complexity of $G$ (Definition 5.4), and let $\mathrm{lc}_{d,\chi}(G)$ be the learning complexity of $G$: the minimum over all learning sequences for $G$ of $\max_i(a_i+q_i)$, with the uniform rank bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$ (Eq. (4.47)). Then
--   $$
--   \mathrm{lc}_{d,\chi}(G)\;\le\;\min\Big\{\,n,\;3\max\big\{1,\lceil \mathrm{cc}(G)\log_d\chi\rceil\big\}\Big\}.
--   $$
--
--   This is the first inequality of Eq. (5.9) in Corollary 5.6 of the source. It is the same as conjunct (1.7) of Theorem 1.3. The bound comes from Lemma 5.5 applied to an optimal contraction sequence. The resulting learning sequence has two components per step, and every rank bound is at most $\chi^{\mathrm{cc}(G)}$. The bound $n$ comes from the trivial one-step learning sequence.
--
--   **Formalization Note** $\lceil \mathrm{cc}(G)\log_d\chi\rceil$ is written $\mathrm{clog}_d(\chi^{\mathrm{cc}(G)})$, the least $q$ with $\chi^{\mathrm{cc}(G)}\le d^q$; the two agree for $d\ge2$, $\chi\ge1$. The second inequality of (5.9), the treewidth bound $\mathrm{cc}(G)\le(\mathrm{tw}(G)+1)\Delta(G)$ (Lemma 5.11), is a separate statement and is not part of this theorem.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106, Section 5.2, Corollary 5.6, Eq. (5.9) (first inequality), p.42; same as Theorem 1.3 Eq. (1.7)

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.S5
theorem corollary_5_6 : ∀ (n d χ : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 2 ≤ n → 2 ≤ d → 1 ≤ χ →
      lcGraph d G χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ cc G))) := by sorry
end AgnosticTNS.Aux.S5
