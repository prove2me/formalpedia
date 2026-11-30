-- Prove2me | Theorems.hex_19.hex_55.Thm_AgnosticTNS_Aux_LCK_lc_complete_graph
-- name    : AgnosticTNS.Aux.LCK.lc_complete_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:47:51.998839+00:00
-- url     : https://prove2.me/theorems/19553ea1-a94a-4f2d-a233-e5eb15cf2c41
-- title:
--   Learning complexity of the complete graph: $\mathrm{lc}_{2,2}(K_n)=n$
-- statement:
--   Let $K_n$ be the complete graph on the vertex set $[n]$ and take local dimension $d=2$ and bond dimension $\chi=2$. The learning complexity of a graph is
--   $$
--   \mathrm{lc}_{d,\chi}(G)=\min_{\mathcal L}\ \max_{i\in[L]}\bigl(a_i+q_i\bigr),
--   $$
--   the minimum over all learning sequences $\mathcal L=(S_i,I_i,F_i)_{i=1}^L$ for $G$, where $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$, $q_i=\lceil\log_d r_i\rceil$ and $a_i=|F_i|+\sum_{j\in I_i}q_j$ (Eqs. (4.41)–(4.47)). Then
--
--   $$
--   \mathrm{lc}_{2,2}(K_n)=n .
--   $$
--
--   The upper bound comes from the one-step sequence $S_1=F_1=V$. For the lower bound, a leaf step $i$ of any learning sequence has $S_i=F_i$ of some size $s\ge1$ and $|\mathrm{cut}_{K_n}(S_i)|=s(n-s)$, so it contributes $s+s(n-s)\ge n$. Together with $\mathrm{cc}(K_n)=\Theta(n^2)$ this separates learning complexity from contraction complexity.
--
--   **Formalization Note** `lcGraph` is defined as an `sInf`; the statement also holds for $n=0$, where no learning sequence exists and the `sInf` of the empty set is $0$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.14, Eqs. (5.36)–(5.37), p.46

import Mathlib
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.LCK

theorem lc_complete_graph (n : ℕ) : lcGraph 2 (⊤ : SimpleGraph (Fin n)) 2 = n := by sorry

end AgnosticTNS.Aux.LCK
