-- Prove2me | Theorems.hex_41.hex_1c.Thm_RamanujanLostNotebook_PartI_lemma_8_2_7
-- name    : RamanujanLostNotebook.PartI.lemma_8_2_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:04:39.337423+00:00
-- url     : https://prove2.me/theorems/411c6c04-7ab8-4b87-a7e0-9fce3cf30597
-- title:
--   Signed denominator limits in three residue classes
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. The continuants have P_0=0,P_1=1,Q_0=Q_1=1, and T_N=(1+q^(N-1))*T_(N-1)-T_(N-2) for N>=2, for T=P,Q at a=0; at N>=2 the modified T_N(a) is T_N(0)+a*T_(N-1)(0). Put A=(w^2*q;q)_infinity, B=(w*q;q)_infinity, C=(q^2;q^3)_infinity, D=(q;q^3)_infinity. For |q|<1, a primitive cube root w and epsilon in {-1,0,1}, as v tends to infinity, (-1)^v*Q_(3v+epsilon+1)(0) tends to (-w)^(epsilon+1)*(1-w^2)*(A/B-w^(epsilon-1))*B*D/3. Differs from the printed source: the print fixes w=e^{2πi/3}; we state both primitive cube roots, the second following by complex conjugation.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the print fixes w=e^{2πi/3}; we state both primitive cube roots, the second following by complex conjugation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.7, p. 207, eq. (8.2.21).

import Mathlib
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_8_2_7 (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) :
    Filter.Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds ((1 / 3 : ℂ) * (-w) ^ (epsilon + 1) * (1 - w ^ 2) * (qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon - 1)) * qPochInf (w * q) q * qPochInf q (q ^ 3))) := by sorry
end RamanujanLostNotebook.PartI
