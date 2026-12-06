-- Prove2me | Theorems.hex_2f.hex_23.Thm_RamanujanLostNotebook_PartI_entry_12_3_2
-- name    : RamanujanLostNotebook.PartI.entry_12_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:34.300331+00:00
-- url     : https://prove2.me/theorems/2f2302ee-9985-4486-84be-5a61de2d0e69
-- title:
--   Difference of quadratic q-series equals a theta product quotient
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0; ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 2)) ((n + 1))) * (qPoch (((-q) / a)) ((q ^ 2)) ((n + 1)))) ≠ 0; ((qPochInf ((-a)) (q)) * (qPochInf (((-q) / a)) (q))) ≠ 0. Put s0(n)=(((((-1) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n)))) (n∈ℕ); s1(n)=(((((-1) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ ((n + 1) ^ 2))) / ((qPoch (((-a) * q)) ((q ^ 2)) ((n + 1))) * (qPoch (((-q) / a)) ((q ^ 2)) ((n + 1))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, (S0 - ((1 + (1 / a)) * S1)) = (((qPochInf (q) ((q ^ 2))) * (thetaPhi ((-q)))) / ((qPochInf ((-a)) (q)) * (qPochInf (((-q) / a)) (q)))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.2, p. 265, eq. (12.3.2).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_2 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (((-a) * q)) ((q ^ 2)) ((n + 1))) * (qPoch (((-q) / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd2 : ((qPochInf ((-a)) (q)) * (qPochInf (((-q) / a)) (q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch ((-a)) ((q ^ 2)) ((n + 1))) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))))
    let s1 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ ((n + 1) ^ 2))) / ((qPoch (((-a) * q)) ((q ^ 2)) ((n + 1))) * (qPoch (((-q) / a)) ((q ^ 2)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℕ, s0 n) - ((1 + (1 / a)) * (∑' n : ℕ, s1 n))) = (((qPochInf (q) ((q ^ 2))) * (thetaPhi ((-q)))) / ((qPochInf ((-a)) (q)) * (qPochInf (((-q) / a)) (q)))) := by sorry
end RamanujanLostNotebook.PartI
