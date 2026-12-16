-- Prove2me | Theorems.hex_19.hex_35.Thm_RamanujanLostNotebook_PartII_entry_6_5_2_b
-- name    : RamanujanLostNotebook.PartII.entry_6_5_2_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:28:32.910243+00:00
-- url     : https://prove2.me/theorems/193507fd-8fed-40ef-a2ec-12c29b274f42
-- title:
--   Even-length general theta quotient
-- statement:
--   Write (x;r)_k=∏_{j=0}^{k−1}(1−x r^j), (x;r)_∞=∏_{j≥0}(1−x r^j). All parameters are complex and |q|<1. s sums n≥0, bt sums all integers, fs(f,M) sums 0≤n<M; qp and ip denote these finite and infinite symbols. th(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j−1)/2}; psi(q)=∑_{n≥0}q^{n(n+1)/2}, phi(q)=∑_{j∈ℤ}q^{j²}, ef(q)=(q;q)_∞, pt(a,q)=∑_{n≥0}a^nq^{n(n+1)/2}, omega=exp(2πi/3). In the displayed executable notation, lambda n: E means n↦E, ** means exponentiation, and // means exact integer division; //2 is exact at all specified indices. The Lean names qPoch, qPochInf, ramanujanTheta, thetaPhi, thetaPsi, eulerF, ch06PartialTheta, and ch06WarnaarKernel correspond to qp, ip, th, phi, psi, ef, pt, and wk respectively. Additional hypotheses, in explicit mathematical syntax: ∀ k : ℕ, qPoch q q k ≠ 0; (eulerF q) ≠ 0. The identity is s(lambda n: q**n/qp(q,q,2*n)) = th(q**5,q**3)/ef(q). All infinite families in this expression are summable or multipliable, as asserted in the conclusion. Differs from the printed source: We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
--
--   **Discrepancy from the printed source.** We explicitly restrict every finite/product/theta quotient to its nonzero-denominator locus; the print does not always list these conditions. The independent pre-compile audit confirms the regular-locus interpretation; maximum scaled residual <1e-99 (numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.2, p. 137, eq. (6.5.8).

import Mathlib
import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_6_5_2_b (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch q q k ≠ 0)
    (hden2 : (eulerF q) ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / (qPoch q q (2 * n))))) ∧
    (Summable (fun k : ℤ => (q ^ 5) ^ (k * (k + 1) / 2).toNat * (q ^ 3) ^ (k * (k - 1) / 2).toNat)) ∧
    (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
    ((∑' n : ℕ, ((q ^ n) / (qPoch q q (2 * n)))) = ((ramanujanTheta (q ^ 5) (q ^ 3)) / (eulerF q))) := by sorry
end RamanujanLostNotebook.PartII
