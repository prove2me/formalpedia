-- Prove2me | Theorems.hex_44.hex_3f.Thm_RamanujanLostNotebook_PartI_entry_12_4_3
-- name    : RamanujanLostNotebook.PartI.entry_12_4_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:15.240208+00:00
-- url     : https://prove2.me/theorems/443fa24d-9376-4f75-ba95-00207a3b4954
-- title:
--   Quartic series plus an odd-pole series
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); thetaPsi(t)=∑_{k≥0}t^(k(k+1)/2). Assume ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 4)) / a)) ((q ^ 4)) (n))) ≠ 0; ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0; (((((qPochInf (q) ((q ^ 2))) * (qPochInf ((-a)) ((q ^ 4)))) * (qPochInf (((-(q ^ 4)) / a)) ((q ^ 4)))) * (qPochInf ((a * q)) ((q ^ 2)))) * (qPochInf ((q / a)) ((q ^ 2)))) ≠ 0. Put s0(n)=(((((-1) ^ n) * (qPoch ((q ^ 2)) ((q ^ 4)) (n))) * (q ^ (2 * (n ^ 2)))) / ((qPoch ((-a)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 4)) / a)) ((q ^ 4)) (n)))) (n∈ℕ); s1(n)=(((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, (S0 + ((1 + (1 / a)) * S1)) = ((((qPochInf (((-a) * (q ^ 2))) ((q ^ 4))) * (qPochInf (((-(q ^ 2)) / a)) ((q ^ 4)))) * (thetaPsi (q))) / (((((qPochInf (q) ((q ^ 2))) * (qPochInf ((-a)) ((q ^ 4)))) * (qPochInf (((-(q ^ 4)) / a)) ((q ^ 4)))) * (qPochInf ((a * q)) ((q ^ 2)))) * (qPochInf ((q / a)) ((q ^ 2))))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. The book divides the manuscript formula by 1+a before printing (12.4.6), as noted on p.274; the editors’ normalization is kept.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. The book divides the manuscript formula by 1+a before printing (12.4.6), as noted on p.274; the editors’ normalization is kept.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.3, p. 274, eq. (12.4.6).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_12_4_3 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 4)) / a)) ((q ^ 4)) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd2 : (((((qPochInf (q) ((q ^ 2))) * (qPochInf ((-a)) ((q ^ 4)))) * (qPochInf (((-(q ^ 4)) / a)) ((q ^ 4)))) * (qPochInf ((a * q)) ((q ^ 2)))) * (qPochInf ((q / a)) ((q ^ 2)))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch ((q ^ 2)) ((q ^ 4)) (n))) * (q ^ (2 * (n ^ 2)))) / ((qPoch ((-a)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 4)) / a)) ((q ^ 4)) (n))))
    let s1 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ (n + 1))) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧
      ((∑' n : ℕ, s0 n) + ((1 + (1 / a)) * (∑' n : ℕ, s1 n))) = ((((qPochInf (((-a) * (q ^ 2))) ((q ^ 4))) * (qPochInf (((-(q ^ 2)) / a)) ((q ^ 4)))) * (thetaPsi (q))) / (((((qPochInf (q) ((q ^ 2))) * (qPochInf ((-a)) ((q ^ 4)))) * (qPochInf (((-(q ^ 4)) / a)) ((q ^ 4)))) * (qPochInf ((a * q)) ((q ^ 2)))) * (qPochInf ((q / a)) ((q ^ 2))))) := by sorry
end RamanujanLostNotebook.PartI
