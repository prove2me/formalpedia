-- Prove2me | Theorems.hex_33.hex_00.Thm_AgnosticTNS_Aux_C58_tree_decomposition_resource_bounds
-- name    : AgnosticTNS.Aux.C58.tree_decomposition_resource_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:47:04.407635+00:00
-- url     : https://prove2.me/theorems/33002e79-36c6-4e6e-bece-b174342665d9
-- title:
--   Corollary 5.8: learning sequence with $r_i d^{a_i}\le d^2\chi^{3(\Delta(t+1)-1)}$ from a tree decomposition
-- statement:
--   This is the resource bound behind Corollary 5.8 (A tree decomposition and degree bound) of Caro–McHugh–Strelchuk.
--
--   Let $G=([n],E)$ be a connected simple graph with $n\ge2$ vertices and maximum degree $\Delta=\Delta(G)$. Let $d\ge2$ and $\chi\ge1$. Suppose a tree decomposition $(\mathcal T,(B_s)_s)$ of $G$ of width at most $t$ is given: every vertex lies in a bag, every edge lies in a bag, the bags containing any vertex form a connected subtree, and $|B_s|\le t+1$.
--
--   Write $C=\Delta(t+1)-1$. Then there is a learning sequence $L$ for $G$ of length $n-1$ such that, for every step $i$, the rank bound $r_i$ and the active subsystem size $a_i$ (Section 4) satisfy
--   $$
--   r_i\le\chi^{C},\qquad r_i\,d^{a_i}\le d^{2}\chi^{3C}.
--   $$
--
--   Substituted into the sample complexity (4.73) of Theorem 4.8, this gives the copy bound (5.18):
--   $$
--   O\Bigl(\tfrac{n^3}{\epsilon^4}\bigl(d^{2}\chi^{3(\Delta(t+1)-1)}+\log(n/\delta)\bigr)\Bigr).
--   $$
--
--   **Formalization Note** $r_i$ and $a_i$ are the platform definitions `AgnosticTNS.rr` and `AgnosticTNS.Supplement.aR`; learning sequences are `AgnosticTNS.LearningSequence`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.8, Eq. (5.18) and proof, p.43; Corollary 5.7, Eqs. (5.14)-(5.17), p.42

import Mathlib
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Classical
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C58

theorem tree_decomposition_resource_bounds {n : ℕ} {ι : Type} [Fintype ι] (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 2 ≤ n)
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Fin n)) (t : ℕ)
    (hcov : ∀ v, ∃ i, v ∈ B i)
    (hedge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i)
    (hconn : ∀ v, (T.induce {i | v ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ t + 1) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      rr G χ Ls i ≤ χ ^ (G.maxDegree * (t + 1) - 1) ∧
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤
        d ^ 2 * χ ^ (3 * (G.maxDegree * (t + 1) - 1)) := by sorry

end AgnosticTNS.Aux.C58
