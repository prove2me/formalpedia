-- Prove2me | Theorems.hex_3e.hex_d1.Thm_RamanujanLostNotebook_PartI_lemma_8_2_5
-- name    : RamanujanLostNotebook.PartI.lemma_8_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:32.57099+00:00
-- url     : https://prove2.me/theorems/3ed1be88-361a-4661-8a2b-6a210af9f4ac
-- title:
--   Difference of two Watson-type series
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. For |q|<1 and nonzero complex a,b, with no factor a*q^(k+1) or (a/b)*q^(k+1) equal to one, all four series of (8.2.15) converge absolutely and their printed difference identity holds. Explicitly put S_j=sum_(n>=0)(-1)^n*a^n*q^(n(n+1)/2+j*n)/((q;q)_n*(aq/b;q)_n), j=0,1, and T_- =sum_(n>=0)(-1)^n*a^(2n)*b^(-n)*q^(n(3n-1)/2)/((q;q)_n*(aq/b;q)_n*(aq;q)_n), with T_+ the same sum with exponent n(3n+1)/2. Then (S_0-S_1)/(aq;q)_infinity=(b/a)*(T_--T_+). Differs from the printed source: Lemma 8.2.5 explicitly excludes only b=0. We also exclude a=0 and every zero finite/infinite denominator factor, retaining the printed b/a quotient rather than its removable extension. These regularity conditions are ours; convergence is concluded, not assumed. The independent pre-compile audit confirms these ordinary-division exclusions: a=0 leaves b/a undefined; a=1/q or a=b/q kills a denominator factor. Its regular-case maximum residual is 1.49e-90 at 90-digit precision, numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Lemma 8.2.5 explicitly excludes only b=0. We also exclude a=0 and every zero finite/infinite denominator factor, retaining the printed b/a quotient rather than its removable extension. These regularity conditions are ours; convergence is concluded, not assumed. The independent pre-compile audit confirms these ordinary-division exclusions: a=0 leaves b/a undefined; a=1/q or a=b/q kills a denominator factor. Its regular-case maximum residual is 1.49e-90 at 90-digit precision, numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.5, p. 205, eq. (8.2.15).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_8_2_5 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (haq : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (habq : ∀ k : ℕ, (a / b) * q ^ (k + 1) ≠ 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n)) ∧ Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (a * q / b) q n)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n - 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) ∧ Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) ∧
      (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n)) n) / qPochInf (a * q) q -
      (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (a * q / b) q n)) n) / qPochInf (a * q) q =
      b / a * (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n - 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) n) - b / a * (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) n) := by sorry
end RamanujanLostNotebook.PartI
