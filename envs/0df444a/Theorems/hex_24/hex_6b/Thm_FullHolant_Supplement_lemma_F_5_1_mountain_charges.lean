-- Prove2me | Theorems.hex_24.hex_6b.Thm_FullHolant_Supplement_lemma_F_5_1_mountain_charges
-- name    : FullHolant.Supplement.lemma_F_5_1_mountain_charges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:17.173053+00:00
-- url     : https://prove2.me/theorems/246bfd18-0856-58a6-b32a-f6b328f5f6aa
-- title:
--   Definition F.5.1 — the support and half-charge descriptions of a mountain agree
-- statement:
--   Let $d \in \mathbb N$, and let $\chi_{2d}(x) = \mathrm{wt}(x) - d$ be the integer half-charge of $x \in \mathbb F_2^{2d}$.
--
--   1. **The negative endpoint.** $\chi_{2d}(x) = -d$ if and only if $x = 0^{2d}$.
--   2. **The positive endpoint.** $\chi_{2d}(x) = d$ if and only if $x = 1^{2d}$.
--   3. **Allowed charges.** $\chi_{2d}(x) \in \{-d, 0, d\}$ if and only if
--   $$x \in \mathrm{HW}^{=}_{2d} \cup \{0^{2d}, 1^{2d}\},$$
--   where $\mathrm{HW}^{=}_{2d}$ is the central layer $2\,\mathrm{wt}(x) = 2d$.
--
--   Applied to the support of an arity-$2d$ signature $M$, items 1–3 give the equivalence in Definition F.5.1. The condition $\operatorname{supp}(M) \subseteq \mathrm{HW}^{=}_{2d} \cup \{0^{2d},1^{2d}\}$ with $M(0^{2d})M(1^{2d}) \neq 0$ is the same as requiring the supported half-charges to lie in $\{-d, 0, d\}$ and include both $-d$ and $d$. In particular, the height $d$ of a mountain is the absolute half-charge of either endpoint.
--
--   **Formalization Note.** The weight is the cardinality of the set of positions where $x$ is `true`; half-charges are integers.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Definition F.5.1 ('supp(M) ⊆ HW=_{2d} ∪ {0^{2d}, 1^{2d}} and M(0^{2d})M(1^{2d}) ≠ 0. Equivalently, {χ_{2d}(x) : M(x) ≠ 0} ⊆ {−d, 0, d}, {−d, d} ⊆ {χ_{2d}(x) : M(x) ≠ 0}. Thus the height is both half the arity and the absolute integer half-charge of either endpoint.'), p.F-25 (PDF p.43); half-charge χ_r(x) = wt(x) − r/2 from §F.3.1.

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Finset

namespace FullHolant.Supplement

theorem lemma_F_5_1_mountain_charges :
    ∀ (d : ℕ) (x : Fin (2 * d) → Bool),
      ((((univ.filter fun i => x i = true).card : ℤ) - d = -d) ↔ x = fun _ => false) ∧
      ((((univ.filter fun i => x i = true).card : ℤ) - d = d) ↔ x = fun _ => true) ∧
      ((((univ.filter fun i => x i = true).card : ℤ) - d = -d ∨
          ((univ.filter fun i => x i = true).card : ℤ) - d = 0 ∨
          ((univ.filter fun i => x i = true).card : ℤ) - d = d) ↔
        (2 * (univ.filter fun i => x i = true).card = 2 * d ∨
          x = (fun _ => false) ∨ x = (fun _ => true))) := by sorry

end FullHolant.Supplement
