-- Prove2me | Theorems.hex_1d.hex_69.Thm_RamanujanLostNotebook_PartI_proposition_2_3_2_a
-- name    : RamanujanLostNotebook.PartI.proposition_2_3_2_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:04.655958+00:00
-- url     : https://prove2.me/theorems/1d69663b-3bce-491c-a0d5-56dd7bcbcb5b
-- title:
--   Positive quadratic-root evaluation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); F(q)=(q;q)_infinity, representing the book f(-q); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q) for the specified fifth root r with r^5=q; R(q)=R(q;q^(1/5)), with the positive real fifth root; FReal(q) is the real value of F(q); Aprime(n)=exp(pi*sqrt(n)/3)*FReal(exp(-2*pi*sqrt(n)))/FReal(exp(-10*pi*sqrt(n))). All sums and products are on the indicated convergent domains. Positive quadratic-root evaluation. Proposition 2.3.2, component a, printed p.71 / one-based PDF p.81.
--   Domain/quantifiers: (n : ℚ) (hn : 0 < n).
--   Assertion (with the definitions above): let Aprime : ℝ := ch02Aprime ((n : ℝ)); (rrG ((Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ)))) : ℂ))) ≠ 0 ∧ (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧ 0 ≤ ((n : ℝ)) ∧ 0 ≤ ((((((Aprime ^ 6) + 11) / 2) * (((Aprime ^ 6) + 11) / 2)) + 1)) ∧ (ch02RReal (Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ))))) ^ 5) = (Real.sqrt ((((((Aprime ^ 6) + 11) / 2) * (((Aprime ^ 6) + 11) / 2)) + 1)) - (((Aprime ^ 6) + 11) / 2)) . Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded. Differs from the printed source: c is substituted as the displayed affine expression rather than supplied by an equality premise.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded. Differs from the printed source: c is substituted as the displayed affine expression rather than supplied by an equality premise.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Proposition 2.3.2, p. 71.

import Mathlib
import Definitions.hex_4c.hex_75.Def_RamanujanLostNotebook_PartI_ch02_ch02Aprime
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem proposition_2_3_2_a (n : ℚ) (hn : 0 < n) :
    let Aprime : ℝ := ch02Aprime ((n : ℝ));
    (rrG ((Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ)))) : ℂ))) ≠ 0 ∧
    (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧
    0 ≤ ((n : ℝ)) ∧
    0 ≤ ((((((Aprime ^ 6) + 11) / 2) * (((Aprime ^ 6) + 11) / 2)) + 1)) ∧
    (ch02RReal (Real.exp (((-2 * Real.pi) * Real.sqrt ((n : ℝ))))) ^ 5) =
      (Real.sqrt ((((((Aprime ^ 6) + 11) / 2) * (((Aprime ^ 6) + 11) / 2)) + 1)) - (((Aprime ^ 6) + 11) / 2)) := by sorry
end RamanujanLostNotebook.PartI
