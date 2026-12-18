-- Prove2me | Theorems.hex_19.hex_4c.Thm_IdentifyControl_VCG_claim_4_5
-- name    : IdentifyControl.VCG.claim_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:25.91738+00:00
-- url     : https://prove2.me/theorems/194c9eb6-0882-5ddc-a285-8cd63e6fa85c
-- title:
--   Claim 4.5: identifying sets for the vertex-cover gadget can avoid $E'$
-- statement:
--   Let $\bar G = (\bar V, \bar E)$ be a loopless undirected graph, let $\ell \ge 2$, and let $G = (V, E)$ be the vertex-cover gadget digraph of the proof of Theorem 4.4. It has nodes $s, t$, $u_e$ for $e \in \bar E$, and $v_i$ for $v \in \bar V$, $i \in [\ell]$, and arcs $E_s = \{(s,u_e)\}$, $E' = \{(u_e, v_i) : v \in e\}$ and $E_i = \{(v_i, t)\}$. Let $X^{\mathrm{path}}_{G,s,t}$ be the set of incidence vectors of the $s$-$t$-paths of $G$.
--
--   If $S \subseteq E$ is identifying for $X^{\mathrm{path}}_{G,s,t}$, then there is a set $S' \subseteq E$ such that
--
--   1. $|S'| \le |S|$,
--   2. $S'$ is identifying for $X^{\mathrm{path}}_{G,s,t}$,
--   3. $S' \cap E' = \emptyset$, and
--   4. for every $i \in [\ell]$ the set
--   $$
--   U_i = \{v \in \bar V : (v_i, t) \in S'\}
--   $$
--   is a vertex cover of $\bar G$.
--
--   This is Claim 4.5 of the source, without its algorithmic part (the construction of $S'$ in polynomial time). In the source it is the step that turns an identifying set for the gadget into $\ell$ vertex covers of $\bar G$.
--
--   **Formalization Note** The graph $\bar G$ is given by `ends : Fin q → Fin p × Fin p` with distinct ends. The copy count satisfies $\ell \ge 2$; in the source $\ell = \lceil 4|\bar E|/\varepsilon \rceil$, which is at least $2$ whenever $\varepsilon < 2|\bar E|$. The source's proof of the claim has a gap in its third case (see the mission discussion); this statement is proved by a different exchange argument.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 4.4, Claim 4.5, p. 11 (PDF 12); proof in Appendix A, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_63.hex_15.Def_IdentifyControl_VCGadget

set_option autoImplicit false

namespace IdentifyControl.VCG

theorem claim_4_5 {p q l : ℕ} (ends : Fin q → Fin p × Fin p) (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (hl : 2 ≤ l) (S : Finset (Arc p q l))
    (hS : IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S) :
    ∃ S' : Finset (Arc p q l), S'.card ≤ S.card ∧
      IsIdentifying ((vcG ends l).Xpath (sN p q l) (tN p q l)) S' ∧ AvoidsE' S' ∧
      ∀ i : Fin l, ∀ e : Fin q, aC (ends e).1 i ∈ S' ∨ aC (ends e).2 i ∈ S' := by sorry

end IdentifyControl.VCG
