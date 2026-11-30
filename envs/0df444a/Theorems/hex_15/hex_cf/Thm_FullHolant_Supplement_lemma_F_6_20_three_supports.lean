-- Prove2me | Theorems.hex_15.hex_cf.Thm_FullHolant_Supplement_lemma_F_6_20_three_supports
-- name    : FullHolant.Supplement.lemma_F_6_20_three_supports
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:31.217145+00:00
-- url     : https://prove2.me/theorems/15cf1eca-dbe6-5a54-b832-321923c92b1c
-- title:
--   Lemma F.6.20 / Proposition F.6.21 — supports of three dependent tensors, and pencils with a zero member
-- statement:
--   Let $X$ be a finite set (in the paper, the Boolean cube of the contracted variables).
--
--   1. **Supports of a dependence.** Let $T_0, T_1, T_2 : X \to \mathbb C$ satisfy a linear relation
--   $$a_0 T_0 + a_1 T_1 + a_2 T_2 = 0, \qquad a_0, a_1, a_2 \neq 0.$$
--   Write $S_i = \{x : T_i(x) \neq 0\}$. Then no point lies in exactly one support: each $S_i$ is contained in the union of the other two. Moreover, if $S_0 = S_1$ and $|S_2| = |S_0|$, then
--   $$S_0 = S_1 = S_2.$$
--   2. **Pencils with a zero member.** Let $A, B : X \to \mathbb C$ and $q_s = A - sB$. If $q_{s_0} = 0$ for some $s_0$, then
--   $$q_s = (s_0 - s)\,B \quad\text{for every } s,$$
--   so all members of the pencil are proportional to $B$.
--
--   In Lemma F.6.20 the three tensors are pairwise nonproportional matching products on the same variables, and their supports are matching cosets of equal dimension. Item 1 is the first step of the case split: either all supports coincide (the one-factor Segre ruling case), or each support is the union of its intersections with the other two. Item 2 settles the zero-member case of Proposition F.6.21, where the matching is trivially independent of the phase.
--
--   **Formalization Note.** Supports are `Finset.filter`s of the universe. The equal-cardinality hypothesis stands in for the paper's 'matching cosets of the same dimension'.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('Let the supports be S_0, S_1, S_2, matching cosets of dimension m/2. No point can belong to just one support. If two supports coincide, the third is contained in them and has the same cardinality, so all coincide'), p.F-44 (PDF p.62); proof of Proposition F.6.21 ('Write a pencil as q_s = A − sB. A zero member makes all other members proportional'), p.F-44 (PDF p.62).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

namespace FullHolant.Supplement

theorem lemma_F_6_20_three_supports {X : Type} [Fintype X] [DecidableEq X] :
    (∀ (T₀ T₁ T₂ : X → ℂ) (a₀ a₁ a₂ : ℂ), a₀ ≠ 0 → a₁ ≠ 0 → a₂ ≠ 0 →
      (∀ x, a₀ * T₀ x + a₁ * T₁ x + a₂ * T₂ x = 0) →
      (∀ x, T₀ x ≠ 0 → T₁ x ≠ 0 ∨ T₂ x ≠ 0) ∧
      (∀ x, T₁ x ≠ 0 → T₀ x ≠ 0 ∨ T₂ x ≠ 0) ∧
      (∀ x, T₂ x ≠ 0 → T₀ x ≠ 0 ∨ T₁ x ≠ 0) ∧
      ((Finset.univ.filter (fun x => T₀ x ≠ 0)) = Finset.univ.filter (fun x => T₁ x ≠ 0) →
        (Finset.univ.filter (fun x => T₂ x ≠ 0)).card =
          (Finset.univ.filter (fun x => T₀ x ≠ 0)).card →
        Finset.univ.filter (fun x => T₂ x ≠ 0) = Finset.univ.filter (fun x => T₀ x ≠ 0))) ∧
    (∀ (A B : X → ℂ) (s₀ : ℂ), (∀ x, A x - s₀ * B x = 0) →
      ∀ (s : ℂ) (x : X), A x - s * B x = (s₀ - s) * B x) := by sorry

end FullHolant.Supplement
