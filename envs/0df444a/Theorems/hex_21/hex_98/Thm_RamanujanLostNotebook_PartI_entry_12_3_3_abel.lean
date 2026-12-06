-- Prove2me | Theorems.hex_21.hex_98.Thm_RamanujanLostNotebook_PartI_entry_12_3_3_abel
-- name    : RamanujanLostNotebook.PartI.entry_12_3_3_abel
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:01.572432+00:00
-- url     : https://prove2.me/theorems/2198a0d6-49fb-487d-9986-8e9bbdfba53d
-- title:
--   Abel-summation reading of the printed divergent series
-- statement:
--   Let q and a be complex numbers with |q|<1 and a≠0. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume for every n∈ℕ that qPoch(−a q²,q²,n) qPoch(−q²/a,q²,n)≠0 and qPoch(−a q,q,n) qPoch(−q/a,q,n)≠0, and that qPochInf(−a q,q) qPochInf(−q/a,q)≠0. Put s0(n)=(-1)^n qPoch(q,q²,n) q^(n²)/(qPoch(−a q²,q²,n) qPoch(−q²/a,q²,n)) and t(n)=(-1)^n qPoch(q,q²,n)/(qPoch(−a q,q,n) qPoch(−q/a,q,n)). Then ∑s0(n) is summable; ∑t(n) is not summable; for every real x with 0≤x<1 the series ∑t(n)xⁿ is summable; and, as x→1⁻ through reals, ∑t(n)xⁿ tends to ∑s0(n) − qPochInf(q,q²) thetaPhi(−q) / (2 qPochInf(−a q,q) qPochInf(−q/a,q)). Differs from the printed source: this is an interpretation, not the printed equality; the ordinary series of (12.3.5), printed p.266 / PDF p.269, diverges, so it is read here by Abel summation, lim_{x→1⁻} ∑ t(n) xⁿ, whose value the book obtains through its limit formula (12.3.6); the statement asserts that the ordinary series is not summable, that every Abel partial series converges, and that the Abel limit equals S0 − (q;q²)_∞ φ(−q) / (2 (−aq;q)_∞ (−q/a;q)_∞), the printed identity read with that value. We make the open-disk domain, nonzero parameter and denominator nonvanishing conditions explicit. The equality of the Abel limit with the book's (12.3.6) value is checked numerically, not proved here.
--
--   **Discrepancy from the printed source.** Differs from the printed source: this is an interpretation, not the printed equality; the ordinary series of (12.3.5), printed p.266 / PDF p.269, diverges, so it is read here by Abel summation, lim_{x→1⁻} ∑ t(n) xⁿ, whose value the book obtains through its limit formula (12.3.6); the statement asserts that the ordinary series is not summable, that every Abel partial series converges, and that the Abel limit equals S0 − (q;q²)_∞ φ(−q) / (2 (−aq;q)_∞ (−q/a;q)_∞), the printed identity read with that value. We make the open-disk domain, nonzero parameter and denominator nonvanishing conditions explicit. The equality of the Abel limit with the book's (12.3.6) value is checked numerically, not proved here.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.3, p. 266, eq. (12.3.5).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_3_abel
    (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, qPoch ((-a) * (q ^ 2)) (q ^ 2) n * qPoch (-(q ^ 2) / a) (q ^ 2) n ≠ 0)
    (hd1 : ∀ n : ℕ, qPoch ((-a) * q) q n * qPoch (-q / a) q n ≠ 0)
    (hd2 : qPochInf ((-a) * q) q * qPochInf (-q / a) q ≠ 0) :
    let s0 : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n ^ 2) /
        (qPoch ((-a) * (q ^ 2)) (q ^ 2) n * qPoch (-(q ^ 2) / a) (q ^ 2) n)
    let t : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n / (qPoch ((-a) * q) q n * qPoch (-q / a) q n)
    Summable s0 ∧ ¬ Summable t ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n : ℕ => t n * (x : ℂ) ^ n)) ∧
      Filter.Tendsto (fun x : ℝ => ∑' n : ℕ, t n * (x : ℂ) ^ n)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((∑' n : ℕ, s0 n) -
          qPochInf q (q ^ 2) * thetaPhi (-q) /
            (2 * qPochInf ((-a) * q) q * qPochInf (-q / a) q))) := by sorry
end RamanujanLostNotebook.PartI
