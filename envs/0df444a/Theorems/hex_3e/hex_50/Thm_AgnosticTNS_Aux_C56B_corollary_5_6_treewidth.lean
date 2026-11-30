-- Prove2me | Theorems.hex_3e.hex_50.Thm_AgnosticTNS_Aux_C56B_corollary_5_6_treewidth
-- name    : AgnosticTNS.Aux.C56B.corollary_5_6_treewidth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:27:28.116579+00:00
-- url     : https://prove2.me/theorems/3e50543f-f4dd-5e3f-9937-894544bd4daa
-- title:
--   Corollary 5.6, Eq. (5.9): $\mathrm{lc}_{d,\chi}(G)\le3\Delta(G)(t+1)\max\{1,\lceil\log_d\chi\rceil\}$
-- statement:
--   This is the full chain (5.9) of Corollary 5.6 of Caro–McHugh–Strelchuk, including the treewidth form of the bound, stated for a given tree decomposition.
--
--   Let $G=([n],E)$ be a connected simple graph with $n\ge2$ vertices and maximum degree $\Delta=\Delta(G)$. Let $d\ge2$ and $\chi\ge1$, and let $C^*=\operatorname{cc}(G)$. Suppose $(\mathcal T,(B_s)_s)$ is a tree decomposition of $G$ of width at most $t$: every vertex lies in a bag, every edge lies in a bag, the bags containing a vertex form a connected subtree, and $|B_s|\le t+1$. Then
--
--   1. $\operatorname{lc}_{d,\chi}(G)\le\min\{n,\ 3\max\{1,\lceil\log_d\chi^{C^*}\rceil\}\}$;
--   2. $\max\{1,C^*\}\le\Delta(t+1)$ (a consequence of (5.12) and (5.27): $C^*\le\Delta(t+1)-1$ and $\Delta(t+1)\ge1$);
--   3. $\operatorname{lc}_{d,\chi}(G)\le 3\,\Delta\,(t+1)\,\max\{1,\lceil\log_d\chi\rceil\}$.
--
--   With $t=\operatorname{tw}(G)$, item 3 is the second inequality of (5.9).
--
--   **Formalization Note** $\lceil C^*\log_d\chi\rceil$ is `Nat.clog d (χ ^ cc G)`. Item 2 is written as `max 1 (cc G) ≤ Δ(t+1) - 1 + 1` with truncated subtraction. $\operatorname{lc}_{d,\chi}(G)$ and $\operatorname{cc}(G)$ are the platform definitions `lcGraph` and `cc`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.6, Eq. (5.9) (second inequality) and its proof, Eqs. (5.10)-(5.12), pp.41-42

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
open Classical
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C56B

theorem corollary_5_6_treewidth {n : ℕ} {ι : Type} [Fintype ι] (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 2 ≤ n)
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Fin n)) (t : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1) :
    lcGraph d G χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ cc G))) ∧
    max 1 (cc G) ≤ G.maxDegree * (t + 1) - 1 + 1 ∧
    lcGraph d G χ ≤ 3 * (G.maxDegree * (t + 1)) * max 1 (Nat.clog d χ) := by sorry

end AgnosticTNS.Aux.C56B
