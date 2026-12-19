-- Prove2me | Theorems.hex_46.hex_7a.Thm_ChoresWMMS_proxy_total_not_preserved
-- name    : ChoresWMMS.proxy_total_not_preserved
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:29.448611+00:00
-- url     : https://prove2.me/theorems/467af601-7b83-53ac-bfcf-1fa001166b75
-- title:
--   The proxy cost need not preserve total cost over the items: $\sum_{q\le|M|}v^\star_i(e_q)<1$ is possible
-- statement:
--   This shows that a sentence in the proof of Claim 6 (Section 4.2, p. 12) is not true in general: "Since the construction of $v^\star_i$ preserves the total cost, the right-hand side equals $\sum_{q=1}^{|M|}v_i(e_q)$", that is,
--   $$
--   \sum_{q=1}^{|M|}v^\star_i(e_q)=\sum_{q=1}^{|M|}v_i(e_q).
--   $$
--   The proxy cost places total mass $W_1+\dots+W_k=1$ on the indices $1,\dots,L_i+n_i+\dots+n_k$. When there are fewer than $L_i+n_i+\dots+n_k$ items, part of this mass lies beyond the last item.
--
--   There is a canonical instance with two agents and two items for which, with $i=2$,
--   $$
--   \sum_{q=1}^{|M|}v^\star_2(e_q)\le\frac23<1=\sum_{q=1}^{|M|}v_a(e_q)\quad\text{for both agents }a .
--   $$
--   In it, the weights are $w=(\tfrac23,\tfrac13)$ and both agents have costs $v(e_1)=\tfrac23$, $v(e_2)=\tfrac13$, so there are $k=2$ groups and $W_1+W_2=1$.
--
--   Concretely, $L_2=W_1/w_2=2$ and $n_2=1$, so $v^\star_2$ equals $w_2=\tfrac13$ on the indices $1,2,3$. With only $|M|=2$ items, the sum over items is $\tfrac23$.
--
--   The proof of Claim 6 is not affected. The identity is used only in the case $v^\star_i(e_s)=0$ with $s\le j\le|M|$. That case forces $s>L_i+n_i+\dots+n_k$, so the proxy mass is fully collected by index $s$; see `ChoresWMMS.claim_6_zero_case`.
--
--   **Formalization Note** The statement exhibits the instance as an existential: it is canonical (`IsCanonical`), it has `numGroups I = 2`, every agent's total cost is $1$, and the proxy sum over items $1,2$ for group $2$ (`proxySum I 2 1 2`) is at most $2/3$, hence strictly below each agent's total cost.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 6, p. 12: 'Since the construction of v*_i preserves the total cost, the right-hand side equals sum_{q=1}^{|M|} v_i(e_q), contradicting the nonnegativity of all costs.'; definition of v*_i on pp. 11-12.

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem proxy_total_not_preserved :
    ∃ I : Instance (Fin 2) (Fin 2), IsCanonical I ∧ numGroups I = 2 ∧
      (∀ a, I.cost a univ = 1) ∧ proxySum I 2 1 2 ≤ 2 / 3 ∧
      ∀ a, proxySum I 2 1 2 < I.cost a univ := by sorry

end ChoresWMMS
