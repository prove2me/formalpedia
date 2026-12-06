-- Prove2me | Theorems.hex_38.hex_66.Thm_RamanujanLostNotebook_PartI_entry_12_5_1
-- name    : RamanujanLostNotebook.PartI.entry_12_5_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:08.364836+00:00
-- url     : https://prove2.me/theorems/3866d6f8-b34c-43d7-8d9a-a7338f0fc8fb
-- title:
--   Linear and quadratic exponents give the same q-series
-- statement:
--   Let q be complex with |q|<1. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k). Assume ∀ n : ℕ, (qPoch (q) ((q ^ 2)) ((n + 1))) ≠ 0. Put s0(n)=(((qPoch ((-(q ^ 2))) ((q ^ 2)) (n)) * (q ^ (n + 1))) / (qPoch (q) ((q ^ 2)) ((n + 1)))) (n∈ℕ); s1(n)=(((qPoch ((-q)) ((q ^ 2)) (n)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q) ((q ^ 2)) ((n + 1))) ^ 2)) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, S0 = S1. Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.5.1, p. 280, eq. (12.5.1).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_12_5_1 (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch (q) ((q ^ 2)) ((n + 1))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-(q ^ 2))) ((q ^ 2)) (n)) * (q ^ (n + 1))) / (qPoch (q) ((q ^ 2)) ((n + 1))))
    let s1 : ℕ → ℂ := fun n => (((qPoch ((-q)) ((q ^ 2)) (n)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q) ((q ^ 2)) ((n + 1))) ^ 2))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = (∑' n : ℕ, s1 n) := by sorry
end RamanujanLostNotebook.PartI
