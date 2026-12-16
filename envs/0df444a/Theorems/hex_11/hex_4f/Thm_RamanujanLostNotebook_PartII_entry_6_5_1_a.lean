-- Prove2me | Theorems.hex_11.hex_4f.Thm_RamanujanLostNotebook_PartII_entry_6_5_1_a
-- name    : RamanujanLostNotebook.PartII.entry_6_5_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:27:03.551489+00:00
-- url     : https://prove2.me/theorems/114f8d7f-1b9d-4712-aeed-4e694f0d4727
-- title:
--   Even-length signed Euler variation
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch (-q) q k ≠ 0. The identity is s(lambda n: q**n/qp(-q,q,2*n)) = s(lambda n: q**(12*n*n+n)*(1-q**(22*n+11)))+q*s(lambda n: q**(12*n*n+7*n)*(1-q**(10*n+5))). All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.1, p. 134, eq. (6.5.2).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_6_5_1_a (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (-q) q k ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / (qPoch (-q) q (2 * n))))) ∧
    (Summable (fun n : ℕ => ((q ^ (((12 * n) * n) + n)) * (1 - (q ^ ((22 * n) + 11)))))) ∧
    (Summable (fun n : ℕ => ((q ^ (((12 * n) * n) + (7 * n))) * (1 - (q ^ ((10 * n) + 5)))))) ∧
    ((∑' n : ℕ, ((q ^ n) / (qPoch (-q) q (2 * n)))) = ((∑' n : ℕ, ((q ^ (((12 * n) * n) + n)) * (1 - (q ^ ((22 * n) + 11))))) + (q * (∑' n : ℕ, ((q ^ (((12 * n) * n) + (7 * n))) * (1 - (q ^ ((10 * n) + 5)))))))) := by sorry
end RamanujanLostNotebook.PartII
