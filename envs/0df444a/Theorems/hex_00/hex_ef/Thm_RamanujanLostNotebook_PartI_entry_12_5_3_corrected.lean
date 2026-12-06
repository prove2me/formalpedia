-- Prove2me | Theorems.hex_00.hex_ef.Thm_RamanujanLostNotebook_PartI_entry_12_5_3_corrected
-- name    : RamanujanLostNotebook.PartI.entry_12_5_3_corrected
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:19.042415+00:00
-- url     : https://prove2.me/theorems/00ef53ae-01e1-401d-8a11-81214fc5532f
-- title:
--   Corrected full-parameter identity
-- statement:
--   Let q and a be complex numbers with |q|<1 and a≠0. Define qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k), qPochInf(x,b)=∏_{k≥0}(1−x b^k), ramanujanTheta(x,y)=∑_{k∈ℤ}x^[k(k+1)/2]y^[k(k−1)/2], and thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume for every n∈ℕ: qPoch(−a²,q⁸,n+1) qPoch(−q⁸/a²,q⁸,n)≠0; qPoch(−a q,q²,n+1) qPoch(−q/a,q²,n+1)≠0; qPoch(−a²q⁴,q⁸,n+1) qPoch(−q⁴/a²,q⁸,n+1)≠0. Also assume a ramanujanTheta(a q,q/a) ramanujanTheta(a²q⁴,1/a²)≠0. Put s0(n)=q^(8n²)/[qPoch(−a²,q⁸,n+1) qPoch(−q⁸/a²,q⁸,n)], s1(n)=q^(2n²+2n+1)/[qPoch(−a q,q²,n+1) qPoch(−q/a,q²,n+1)], and s2(n)=q^[2(2n+1)²]/[qPoch(−a²q⁴,q⁸,n+1) qPoch(−q⁴/a²,q⁸,n+1)], each for n∈ℕ. All three series are absolutely summable, and a∑s0(n)=∑s1(n)+q∑s2(n)+thetaPhi(−q⁴)² qPochInf(q⁴,q⁴)/[a ramanujanTheta(a q,q/a) ramanujanTheta(a²q⁴,1/a²)]. Differs from the printed source: printed p.283 / PDF p.286, (12.5.13), has `a` in the two second-right-series q-Pochhammer arguments; our correction uses `a^2` in both, while retaining the full complex parameter. The book does not make this correction. We make the open-disk domain and denominator nonvanishing explicit and assert convergence in the conclusion. An independent pre-compile audit reported a printed q^7 coefficient defect of -19/36 at a=2/3 and at least 80 supported digits for the repaired formula; this is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: printed p.283 / PDF p.286, (12.5.13), has `a` in the two second-right-series q-Pochhammer arguments; our correction uses `a^2` in both, while retaining the full complex parameter. The book does not make this correction. We make the open-disk domain and denominator nonvanishing explicit and assert convergence in the conclusion. An independent pre-compile audit reported a printed q^7 coefficient defect of -19/36 at a=2/3 and at least 80 supported digits for the repaired formula; this is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.5.3, p. 283, eq. (12.5.13).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_5_3_corrected
    (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ,
      qPoch (-(a ^ 2)) (q ^ 8) (n + 1) *
        qPoch (-(q ^ 8) / (a ^ 2)) (q ^ 8) n ≠ 0)
    (hd1 : ∀ n : ℕ,
      qPoch (-a * q) (q ^ 2) (n + 1) *
        qPoch (-q / a) (q ^ 2) (n + 1) ≠ 0)
    (hd2 : ∀ n : ℕ,
      qPoch (-(a ^ 2) * (q ^ 4)) (q ^ 8) (n + 1) *
        qPoch (-(q ^ 4) / (a ^ 2)) (q ^ 8) (n + 1) ≠ 0)
    (hd3 : a * ramanujanTheta (a * q) (q / a) *
      ramanujanTheta ((a ^ 2) * (q ^ 4)) (1 / (a ^ 2)) ≠ 0) :
    let s0 : ℕ → ℂ := fun n =>
      q ^ (8 * n ^ 2) /
        (qPoch (-(a ^ 2)) (q ^ 8) (n + 1) *
          qPoch (-(q ^ 8) / (a ^ 2)) (q ^ 8) n)
    let s1 : ℕ → ℂ := fun n =>
      q ^ (2 * n ^ 2 + 2 * n + 1) /
        (qPoch (-a * q) (q ^ 2) (n + 1) *
          qPoch (-q / a) (q ^ 2) (n + 1))
    let s2 : ℕ → ℂ := fun n =>
      q ^ (2 * (2 * n + 1) ^ 2) /
        (qPoch (-(a ^ 2) * (q ^ 4)) (q ^ 8) (n + 1) *
          qPoch (-(q ^ 4) / (a ^ 2)) (q ^ 8) (n + 1))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      a * (∑' n : ℕ, s0 n) =
        (∑' n : ℕ, s1 n) + q * (∑' n : ℕ, s2 n) +
          thetaPhi (-(q ^ 4)) ^ 2 * qPochInf (q ^ 4) (q ^ 4) /
            (a * ramanujanTheta (a * q) (q / a) *
              ramanujanTheta ((a ^ 2) * (q ^ 4)) (1 / (a ^ 2))) := by sorry
end RamanujanLostNotebook.PartI
