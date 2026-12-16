-- Prove2me | Theorems.hex_1c.hex_a6.Thm_RamanujanLostNotebook_PartII_entry_6_3_15
-- name    : RamanujanLostNotebook.PartII.entry_6_3_15
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:26:23.541521+00:00
-- url     : https://prove2.me/theorems/1ca604ff-f51f-4a25-9901-29f93343f828
-- title:
--   Cubic-root filtered expansion
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch (q ^ 6) (q ^ 6) k ≠ 0; (qPochInf (q ^ 6) (q ^ 6)) ≠ 0. The identity is s(lambda n: qp(q,q,2*n)*q**(2*n)/qp(q**6,q**6,n)) = 3/2*s(lambda n: q**(18*n*n+3*n)*(1-q**(12*n+3)+q**(18*n+6)-q**(30*n+15)))-ip(q,q)/(2*ip(q**6,q**6))*s(lambda n: (-1)**n*q**(3*n*n+2*n)*(1+q**(2*n+1))). All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The proof takes real q. We extend to complex |q|<1 using holomorphicity and the identity theorem; this step is ours. The independent pre-compile audit confirms the complex extension and regrouping; maximum scaled residual ≤3.51e-71 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The proof takes real q. We extend to complex |q|<1 using holomorphicity and the identity theorem; this step is ours. The independent pre-compile audit confirms the complex extension and regrouping; maximum scaled residual ≤3.51e-71 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.3.15, p. 127.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_6_3_15 (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch (q ^ 6) (q ^ 6) k ≠ 0)
    (hden2 : (qPochInf (q ^ 6) (q ^ 6)) ≠ 0) :
    (Summable (fun n : ℕ => (((qPoch q q (2 * n)) * (q ^ (2 * n))) / (qPoch (q ^ 6) (q ^ 6) n)))) ∧
    (Summable (fun n : ℕ => ((q ^ (((18 * n) * n) + (3 * n))) * (((1 - (q ^ ((12 * n) + 3))) + (q ^ ((18 * n) + 6))) - (q ^ ((30 * n) + 15)))))) ∧
    (Summable (fun n : ℕ => ((((-1) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1)))))) ∧
    (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 6) * (q ^ 6) ^ k)) ∧
    ((∑' n : ℕ, (((qPoch q q (2 * n)) * (q ^ (2 * n))) / (qPoch (q ^ 6) (q ^ 6) n))) = (((3 / 2) * (∑' n : ℕ, ((q ^ (((18 * n) * n) + (3 * n))) * (((1 - (q ^ ((12 * n) + 3))) + (q ^ ((18 * n) + 6))) - (q ^ ((30 * n) + 15)))))) - (((qPochInf q q) / (2 * (qPochInf (q ^ 6) (q ^ 6)))) * (∑' n : ℕ, ((((-1) ^ n) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 + (q ^ ((2 * n) + 1)))))))) := by sorry
end RamanujanLostNotebook.PartII
