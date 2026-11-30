-- Prove2me | Theorems.hex_07.hex_7a.Thm_FullHolant_Supplement_lemma_F_9_5_disjoint_pairs_connected
-- name    : FullHolant.Supplement.lemma_F_9_5_disjoint_pairs_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:11:16.270538+00:00
-- url     : https://prove2.me/theorems/077ab796-1009-55e0-81f8-e98f1b9c0bfc
-- title:
--   Lemma F.9.5 (connectivity) — the graph of disjoint pairs is connected
-- statement:
--   Let $W$ be a finite set with $|W| \ge 5$, and consider the graph whose vertices are the two-element subsets of $W$, with an edge between two pairs exactly when they are disjoint. This graph is connected: any two pairs $e, f \subseteq W$ are joined by a path of disjoint pairs. In fact, if $e$ and $f$ intersect, then $|e \cup f| \le 3$, and any pair $g$ inside $W \setminus (e \cup f)$ gives the path $e - g - f$.
--
--   In the normalization of Lemma F.9.5, applied to $W = V \setminus \{1, 2\}$ with $|V| = 2d \ge 8$ (so $|W| \ge 6$), connectivity propagates the proportionality $C_e \doteq C_f$ of the extracted binary factors along disjoint pairs, so that all factors $C_e$ are proportional to one ordered factor $C$.
--
--   **Formalization Note.** Connectivity is the reflexive–transitive closure of the relation "$a, b \subseteq W$, $|a| = |b| = 2$, $a \cap b = \emptyset$". The bound $|W| \ge 5$ is slightly weaker than the paper's $|W| \ge 6$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.5 ('The graph of disjoint pairs on V∖{1,2} is connected. Indeed, intersecting distinct pairs exclude only three of its at least six variables, leaving a pair disjoint from both'), p.F-62 (PDF p.80).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_5_disjoint_pairs_connected
    {α : Type} [DecidableEq α] (W : Finset α) (hW : 5 ≤ W.card) (e f : Finset α)
    (he : e ⊆ W) (hf : f ⊆ W) (he2 : e.card = 2) (hf2 : f.card = 2) :
    Relation.ReflTransGen
      (fun a b : Finset α => a ⊆ W ∧ b ⊆ W ∧ a.card = 2 ∧ b.card = 2 ∧ Disjoint a b) e f := by sorry

end FullHolant.Supplement
