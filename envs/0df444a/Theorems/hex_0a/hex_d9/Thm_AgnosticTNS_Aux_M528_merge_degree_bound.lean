-- Prove2me | Theorems.hex_0a.hex_d9.Thm_AgnosticTNS_Aux_M528_merge_degree_bound
-- name    : AgnosticTNS.Aux.M528.merge_degree_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:17.887065+00:00
-- url     : https://prove2.me/theorems/0ad92ba2-8072-5e31-ad40-e182c0416c6c
-- title:
--   Merge degree bound $|\mathrm{cut}_G(A\cup B)|+m-1\le 2C$ (Lemma 5.11, Eq. (5.28))
-- statement:
--   This is the degree estimate (5.28) in the proof of Lemma 5.11 of Caro–McHugh–Strelchuk (contraction complexity and the line graph), which shows that a contraction sequence of complexity $C$ in the sense of Definition 5.4 can be simulated, one edge at a time in the convention of Markov and Shi, with degrees at most $2C$.
--
--   Let $G=([n],E)$ be a simple graph and let $(A_1,B_1),\dots,(A_K,B_K)$ be a contraction sequence for $G$ (Definition 5.4) of complexity
--   $$
--   C=\max_{k}\,|\operatorname{cut}_G(A_k\cup B_k)| .
--   $$
--   Fix a step $k$ and let $m=|\{\{u,v\}\in E : u\in A_k,\ v\in B_k\}|$ be the number of edges joining the two merged sets. Then:
--
--   1. $|\operatorname{cut}_G(A_k\cup B_k)|\le C$;
--   2. $m\le\max\{C,1\}$: if one of $A_k,B_k$ was created by an earlier contraction, its current degree is at most $C$ and every joining edge leaves it, so $m\le C$; if both are original vertices, $m\le1$ because $G$ is simple;
--   3. consequently the largest degree created when this merge is carried out by contracting one joining edge and deleting the remaining $m-1$ loops one at a time satisfies
--   $$
--   |\operatorname{cut}_G(A_k\cup B_k)|+m-1\ \le\ 2C .
--   $$
--
--   **Formalization Note** Contraction sequences and their complexity are the platform definitions `AgnosticTNS.Supplement.IsContractionSeq` and `contrComplexity`; item 3 is stated as $|\operatorname{cut}_G(A_k\cup B_k)|+m\le 2C+1$ to avoid truncated subtraction.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Lemma 5.11, Eq. (5.28), pp.44-45; Definition 5.4, p.41

import Mathlib
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open Classical
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.M528

theorem merge_degree_bound {n : ℕ} (G : SimpleGraph (Fin n)) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (k : ℕ) (hk : k < steps.length) :
    (cut G (steps[k].1 ∪ steps[k].2)).card ≤ contrComplexity G steps ∧
    ((Finset.univ : Finset G.edgeSet).filter fun e =>
        ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, e.1 = s(u, v)).card ≤ max (contrComplexity G steps) 1 ∧
    (cut G (steps[k].1 ∪ steps[k].2)).card + ((Finset.univ : Finset G.edgeSet).filter fun e =>
        ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, e.1 = s(u, v)).card ≤ 2 * contrComplexity G steps + 1 := by sorry

end AgnosticTNS.Aux.M528
