-- Prove2me | Theorems.hex_04.hex_a1.Thm_RamanujanLostNotebook_PartI_entry_12_3_9
-- name    : RamanujanLostNotebook.PartI.entry_12_3_9
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:43.573524+00:00
-- url     : https://prove2.me/theorems/04a1fc1d-92eb-44e9-acfc-913608c05ac1
-- title:
--   Odd-pole expansion with a theta denominator
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0; ∀ n : ℕ, ((1 - (a * (q ^ ((2 * n) + 1)))) * (a - (q ^ ((2 * n) + 1)))) ≠ 0; (thetaPhi ((-q))) ≠ 0. Put s0(n)=(((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1))))) (n∈ℕ); s1(n)=(((-1) ^ n) * (((q ^ ((n + 1) ^ 2)) / (1 - (a * (q ^ ((2 * n) + 1))))) + ((q ^ ((n + 1) ^ 2)) / (a - (q ^ ((2 * n) + 1)))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, ((1 + (1 / a)) * S0) = (S1 / (thetaPhi ((-q)))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.9, p. 272, eq. (12.3.20).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_9 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((1 - (a * (q ^ ((2 * n) + 1)))) * (a - (q ^ ((2 * n) + 1)))) ≠ 0)
    (hd2 : (thetaPhi ((-q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))))
    let s1 : ℕ → ℂ := fun n => (((-1 : ℂ) ^ n) * (((q ^ ((n + 1) ^ 2)) / (1 - (a * (q ^ ((2 * n) + 1))))) + ((q ^ ((n + 1) ^ 2)) / (a - (q ^ ((2 * n) + 1))))))
    Summable s0 ∧ Summable s1 ∧
      ((1 + (1 / a)) * (∑' n : ℕ, s0 n)) = ((∑' n : ℕ, s1 n) / (thetaPhi ((-q)))) := by sorry
end RamanujanLostNotebook.PartI
