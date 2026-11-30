-- Prove2me | Theorems.hex_3b.hex_11.Thm_FullHolant_Supplement_theorem_F_A_7_translation_family_kappa
-- name    : FullHolant.Supplement.theorem_F_A_7_translation_family_kappa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:00.289081+00:00
-- url     : https://prove2.me/theorems/3b11f60b-eb90-5310-90ee-18b0681abefd
-- title:
--   Proposition F.A.6 / Theorem F.A.7 — the translation family $P_{pq}=\{\{t,t+h\}\}$ satisfies the splicing constraints (F.61) and has pairwise disjoint adjacent matchings
-- statement:
--   Identify $V = \{0,\dots,7\}$ with $\mathbb F_2^3$ through binary expansions, with addition $\oplus$. For distinct $p, q \in V$ put $h = p \oplus q$ and
--   $$P_{pq} = \{\{t, t \oplus h\} : t \in V \setminus \{p,q\}\},$$
--   which is row $h$ of (F.62) with the edge $pq$ removed. For a perfect matching $M$ of a six-element set and a pair $r = \{u, v\}$ of its points, let $\kappa_r(M)$ be the two-edge matching obtained as follows. If $r \in M$, delete that edge. Otherwise let $u', v'$ be the mates of $u, v$ in $M$, remove $uu'$ and $vv'$, add $u'v'$, and keep the remaining edge.
--
--   1. Each $P_{pq}$ is a perfect matching of $V \setminus \{p,q\}$: it has three edges, and the mate of every $v \notin \{p,q\}$ is $v \oplus p \oplus q$.
--   2. **Splicing constraints (F.61).** For all disjoint pairs $e, r$,
--   $$\kappa_r(P_e) = \kappa_e(P_r).$$
--   3. **Disjointness.** If $A \neq B$ are pairs with $A \cap B \neq \varnothing$, then $P_A \cap P_B = \varnothing$.
--
--   So the translation family of (F.62) satisfies the constraints of Proposition F.A.6 and the disjointness hypothesis of Theorem F.A.7, and it is the family that remains in that classification. It is the matching structure used in the arity-eight analysis of Section F.9.
--
--   **Formalization Note.** Labels are natural numbers below $8$, $\oplus$ is `^^^`, and edges are ordered pairs $(\min, \max)$ collected in a `Finset (ℕ × ℕ)`. The mate of $u$ in $M$ is read off from the unique edge containing $u$. All claims are finite checks closed by `decide +kernel`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.A.2.3: definition of κ_r(P_e) ('If r ∈ P_e, delete that edge. Otherwise let u′, v′ be the mates of u, v, remove uu′ and vv′, add u′v′, and retain the unique untouched edge'), p.F-77 (PDF p.95); Proposition F.A.6, Equations (F.61)–(F.62) ('For a deleted pair p, q, removing the edge pq from the row h = p+q gives P_pq'), p.F-77; Theorem F.A.7 ('If P_A ∩ P_B = ∅ whenever A ≠ B and A ∩ B ≠ ∅ ... P_pq = {{t, t+h} : t ∈ F_2^3 \ {p,q}}'), p.F-78 (PDF p.96).

import Mathlib

namespace FullHolant.Supplement

theorem theorem_F_A_7_translation_family_kappa :
    let P : ℕ → ℕ → Finset (ℕ × ℕ) := fun p q =>
      (((List.range 8).filter (fun t => t < t ^^^ (p ^^^ q) ∧ t ≠ p ∧ t ≠ q)).map
        (fun t => (t, t ^^^ (p ^^^ q)))).toFinset
    let nrm : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let mate : Finset (ℕ × ℕ) → ℕ → ℕ := fun M u =>
      (M.filter (fun e => e.1 = u)).sum Prod.snd + (M.filter (fun e => e.2 = u)).sum Prod.fst
    let κ : ℕ × ℕ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun r M =>
      if nrm r.1 r.2 ∈ M then M.erase (nrm r.1 r.2)
      else insert (nrm (mate M r.1) (mate M r.2))
        ((M.erase (nrm r.1 (mate M r.1))).erase (nrm r.2 (mate M r.2)))
    (∀ p < 8, ∀ q < 8, p < q →
        (P p q).card = 3 ∧ ∀ v < 8, v ≠ p → v ≠ q → mate (P p q) v ^^^ v = p ^^^ q) ∧
    (∀ p < 8, ∀ q < 8, ∀ r < 8, ∀ s < 8, p < q → r < s →
        p ≠ r → p ≠ s → q ≠ r → q ≠ s → κ (r, s) (P p q) = κ (p, q) (P r s)) ∧
    (∀ p < 8, ∀ q < 8, ∀ r < 8, ∀ s < 8, p < q → r < s → (p, q) ≠ (r, s) →
        (p = r ∨ p = s ∨ q = r ∨ q = s) → P p q ∩ P r s = ∅) := by sorry

end FullHolant.Supplement
