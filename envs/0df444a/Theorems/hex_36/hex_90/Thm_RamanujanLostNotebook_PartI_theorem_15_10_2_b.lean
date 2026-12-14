-- Prove2me | Theorems.hex_36.hex_90.Thm_RamanujanLostNotebook_PartI_theorem_15_10_2_b
-- name    : RamanujanLostNotebook.PartI.theorem_15_10_2_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:49.900892+00:00
-- url     : https://prove2.me/theorems/36904dba-cf80-4a54-987a-0a5023346614
-- title:
--   Order-six incomplete elliptic integral b
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) of (15.10.1), p.365. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. E(m;a,b)=∫_a^b(1-m sin²φ)^{-1/2}dφ, oriented interval integral. The parameter m is the squared modulus, not the modulus. For m<1 the denominator is strictly positive for every real φ and finite intervals are integrable. For 0<q<1, the integrable expression ∫₀^q F(t)F(t²)F(t³)F(t⁶)/√t dt equals E(3/4;0,arctan(4√v₆))/2. Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The source writes cot^{-1}(1/(4√v₆)); we use the equal principal value arctan(4√v₆) for v₆>0. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.32e-82. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The source writes cot^{-1}(1/(4√v₆)); we use the equal principal value arctan(4√v₆) for v₆>0. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.32e-82. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Theorem 15.10.2, p. 365, eq. (15.10.2).

import Mathlib
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c9.hex_9e.Def_RamanujanLostNotebook_PartI_ch15_ch15V6
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem theorem_15_10_2_b (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 2) * ch15F (t ^ 3) * ch15F (t ^ 6) / Real.sqrt t) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 2) * ch15F (t ^ 3) * ch15F (t ^ 6) / Real.sqrt t) = (1 / 2 : ℝ) * ch15Elliptic (3 / 4 : ℝ) 0
      (Real.arctan (4 * Real.sqrt (ch15V6 q))) := by sorry
end RamanujanLostNotebook.PartI
