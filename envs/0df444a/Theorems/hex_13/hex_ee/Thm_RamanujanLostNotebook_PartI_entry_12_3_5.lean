-- Prove2me | Theorems.hex_13.hex_ee.Thm_RamanujanLostNotebook_PartI_entry_12_3_5
-- name    : RamanujanLostNotebook.PartI.entry_12_3_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:59.327055+00:00
-- url     : https://prove2.me/theorems/13eeba64-f002-4763-8dd6-1d112fa50682
-- title:
--   Cubic dissection with three unilateral series
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k). Assume ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 3)) (n))) ≠ 0; ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 3)) ((n + 1)))) ≠ 0; ∀ n : ℕ, ((qPoch (((-q) / a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-a) * (q ^ 2))) ((q ^ 3)) ((n + 1)))) ≠ 0; (((qPochInf ((q ^ 3)) ((q ^ 3))) * (qPochInf ((-a)) (q))) * (qPochInf (((-q) / a)) (q))) ≠ 0. Put s0(n)=((q ^ (3 * (n ^ 2))) / ((qPoch ((-a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 3)) (n)))) (n∈ℕ); s1(n)=((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch (((-a) * q)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 3)) ((n + 1))))) (n∈ℕ); s2(n)=((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch (((-q) / a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-a) * (q ^ 2))) ((q ^ 3)) ((n + 1))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, ((S0 - S1) - (S2 / a)) = (((qPochInf (q) (q)) ^ 2) / (((qPochInf ((q ^ 3)) ((q ^ 3))) * (qPochInf ((-a)) (q))) * (qPochInf (((-q) / a)) (q)))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. The book has already divided the manuscript identity by 1+a, as noted on p.268; this normalization is the editors’ and is kept here.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. The book has already divided the manuscript identity by 1+a, as noted on p.268; this normalization is the editors’ and is kept here.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.5, p. 268, eq. (12.3.10).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_5 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 3)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 3)) ((n + 1)))) ≠ 0)
    (hd2 : ∀ n : ℕ, ((qPoch (((-q) / a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-a) * (q ^ 2))) ((q ^ 3)) ((n + 1)))) ≠ 0)
    (hd3 : (((qPochInf ((q ^ 3)) ((q ^ 3))) * (qPochInf ((-a)) (q))) * (qPochInf (((-q) / a)) (q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (3 * (n ^ 2))) / ((qPoch ((-a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 3)) / a)) ((q ^ 3)) (n))))
    let s1 : ℕ → ℂ := fun n => ((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch (((-a) * q)) ((q ^ 3)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 3)) ((n + 1)))))
    let s2 : ℕ → ℂ := fun n => ((q ^ (((3 * (n ^ 2)) + (3 * n)) + 1)) / ((qPoch (((-q) / a)) ((q ^ 3)) ((n + 1))) * (qPoch (((-a) * (q ^ 2))) ((q ^ 3)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      (((∑' n : ℕ, s0 n) - (∑' n : ℕ, s1 n)) - ((∑' n : ℕ, s2 n) / a)) = (((qPochInf (q) (q)) ^ 2) / (((qPochInf ((q ^ 3)) ((q ^ 3))) * (qPochInf ((-a)) (q))) * (qPochInf (((-q) / a)) (q)))) := by sorry
end RamanujanLostNotebook.PartI
