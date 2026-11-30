-- Prove2me | Theorems.hex_1a.hex_bb.Thm_AgnosticTNS_Aux_T654_tree_cut_resource_bound
-- name    : AgnosticTNS.Aux.T654.tree_cut_resource_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:25:04.410136+00:00
-- url     : https://prove2.me/theorems/1abba58d-ca9e-58c2-be58-20963ed7c6a0
-- title:
--   Tree-cut schedule: $r_id^{a_i}\le\chi^kd^{k(1+b\kappa)}\le(d\chi)^{k(b+1)}$
-- statement:
--   This is the resource estimate (6.53)–(6.55) in the proof of Theorem 6.18 (tomography using a tree-cut decomposition).
--
--   Let $G$ be a graph on $[n]$ with $n\ge1$, let $d\ge2$ and $\chi\ge1$, and let $(\mathcal T,\mathcal X)$ be a tree-cut decomposition of $G$ of width at most $k$. Then the learning sequence of the tree schedule (Remark 5.13) has length $L=m\le n$, and with $b=\max_j|I_j|$ (the maximum number of children) and $\kappa=\max\{1,\lceil\log_d\chi\rceil\}$, every step $i$ satisfies
--
--   $$
--   r_i\,d^{a_i}\ \le\ \chi^k d^{\,k(1+b\kappa)}\ \le\ (d\chi)^{k(b+1)} .
--   $$
--
--   Here $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$ and $a_i=|F_i|+\sum_{j\in I_i}\lceil\log_d r_j\rceil$. Through the precise bound (4.73) of Theorem 4.8, this gives the copy bound (6.49), $O\bigl(m^3\epsilon^{-4}(\chi^kd^{k(1+b\kappa)}+\log(m/\delta))\bigr)$, and its simplification (6.50).
--
--   **Formalization Note** The proof imports the platform theorem `AgnosticTNS.Aux.TCS.tree_cut_schedule_bounds` (Eqs. (5.34)–(5.35)), which constructs the schedule on the tree $\hat T$ obtained by removing empty bags.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Theorem 6.18, proof, Eqs. (6.53)–(6.55), pp.60–61

import Mathlib
import Theorems.hex_eb.hex_96.Thm_AgnosticTNS_Aux_TCS_tree_cut_schedule_bounds
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.T654

theorem tree_cut_resource_bound (n d χ k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hχ : 1 ≤ χ) (hw : tcWidth G D ≤ k) :
    ∃ Ls : LearningSequence n, Ls.L ≤ n ∧ ∀ i,
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        χ ^ k * d ^ (k * (1 + (Finset.univ.sup fun j => (Ls.I j).card) * max 1 (Nat.clog d χ))) ∧
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        (d * χ) ^ (k * ((Finset.univ.sup fun j => (Ls.I j).card) + 1)) := by sorry

end AgnosticTNS.Aux.T654
