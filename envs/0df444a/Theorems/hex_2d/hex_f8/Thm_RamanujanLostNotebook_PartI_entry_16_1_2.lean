-- Prove2me | Theorems.hex_2d.hex_f8.Thm_RamanujanLostNotebook_PartI_entry_16_1_2
-- name    : RamanujanLostNotebook.PartI.entry_16_1_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:26:15.729975+00:00
-- url     : https://prove2.me/theorems/2df88004-4c53-4203-a391-b2386d12642e
-- title:
--   A shifted Gaussian product integral as a reciprocal product
-- statement:
--   Let a be complex, m,k real, k nonzero, |a|<1 and |a| exp(2mk)<1. Put q=exp(-2k^2), with (z;q)_infinity=product over j>=0 of (1-z q^j) and (q;q)_n=product over j=1,...,n of (1-q^j). The function f(x)=exp(-x^2+2mx)(-a exp(-k^2+2kx);q)_infinity is absolutely integrable, (a exp(2mk);q)_infinity is nonzero, and its integral equals sqrt(pi) exp(m^2)/(a exp(2mk);q)_infinity. Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. We also require |a| exp(2mk)<1, which the printed |a|<1 does not imply. The shifted proof on p.369 uses the geometric parameter a exp(2mk); at a=exp(-2),m=k=1 the printed right denominator has the zero factor 1-1. This domain repair is ours, not an editorial correction.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. We also require |a| exp(2mk)<1, which the printed |a|<1 does not imply. The shifted proof on p.369 uses the geometric parameter a exp(2mk); at a=exp(-2),m=k=1 the printed right denominator has the zero factor 1-1. This domain repair is ours, not an editorial correction.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.2, p. 367, eq. (16.1.4).

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_16_1_2 (a : ℂ) (m k : ℝ) (hk : k ≠ 0) (ha : ‖a‖ < 1)
    (hgeom : ‖a‖ * Real.exp (2 * m * k) < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * qPochInf (-a * (Real.exp (-(k ^ 2) + 2 * k * x) : ℂ)) q
    Integrable f ∧ qPochInf (a * (Real.exp (2 * m * k) : ℂ)) q ≠ 0 ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) / qPochInf (a * (Real.exp (2 * m * k) : ℂ)) q := by sorry
end RamanujanLostNotebook.PartI
