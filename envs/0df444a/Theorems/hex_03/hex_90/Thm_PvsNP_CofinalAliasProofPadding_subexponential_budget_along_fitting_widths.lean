-- Prove2me | Theorems.hex_03.hex_90.Thm_PvsNP_CofinalAliasProofPadding_subexponential_budget_along_fitting_widths
-- name    : PvsNP.CofinalAliasProofPadding.subexponential_budget_along_fitting_widths
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T09:32:52.362214+00:00
-- url     : https://prove2.me/theorems/03907291-b1c8-5246-a2db-605f32915fee
-- title:
--   Subexponential ambient budgets remain exponentially bounded after cofinal width alignment
-- statement:
--   Let $b_j$ be strictly increasing natural widths, let $r_j$ be natural ranks, and fix a positive integer $C$ such that $b_{j+1}\le C(r_j+1)$. Let $S(m)$ be a natural budget on ambient width $m$, and prescribe a set of allowed ambient widths. Assume that for every positive integer $D$ and every cutoff, some allowed $m$ above that cutoff satisfies $S(m)\le 2^{\lfloor m/D\rfloor}$. Then for every minimum index there are an allowed $m$ and an index $j$ at least that large such that $b_j\le m<b_{j+1}$ and $S(m)\le 2^{r_j}$.
-- source:
--   Finite width alignment for proof circuits on canonical padded aliases. The statement is independent of the choice of encoding and verifier.

import Mathlib

set_option autoImplicit false

theorem PvsNP.CofinalAliasProofPadding.subexponential_budget_along_fitting_widths
    (width rank budget : ℕ → ℕ) (allowed : ℕ → Prop) (ratio : ℕ)
    (pos : 0 < ratio) (increasing : StrictMono width)
    (nextWidth : ∀ j, width (j+1) ≤ (rank j + 1)*ratio)
    (good : ∀ divisor > 0, ∀ lower, ∃ m ≥ lower, allowed m ∧ budget m ≤ 2^(m/divisor))
    (minimum : ℕ) :
    ∃ m j, allowed m ∧ minimum ≤ j ∧ width j ≤ m ∧ m < width (j+1) ∧
      budget m ≤ 2^(rank j) := by sorry
