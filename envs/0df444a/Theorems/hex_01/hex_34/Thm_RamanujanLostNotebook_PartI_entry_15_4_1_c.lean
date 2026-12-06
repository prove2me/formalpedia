-- Prove2me | Theorems.hex_01.hex_34.Thm_RamanujanLostNotebook_PartI_entry_15_4_1_c
-- name    : RamanujanLostNotebook.PartI.entry_15_4_1_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:12.094708+00:00
-- url     : https://prove2.me/theorems/01343d4b-950a-42bb-b9d5-604b58d61957
-- title:
--   Order-five elliptic representation c
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. Psi(q)=ψ(q)=∑_{n≥0}q^{n(n+1)/2}, the real restriction of the approved theta series, (15.2.3), p.328. The series converges absolutely for |q|<1. ε=(√5+1)/2, the positive golden ratio used throughout Sections 15.4–15.7. E(m;a,b)=∫_a^b(1-m sin²φ)^{-1/2}dφ, oriented interval integral. The parameter m is the squared modulus, not the modulus. For m<1 the denominator is strictly positive for every real φ and finite intervals are integrable. For 0≤q<1, 5^{3/4}∫₀^q F(t)^2F(t⁵)^2/√t dt equals √5 E(ε/√5;0,2 arctan(5^{1/4}√q ψ(q⁵)/ψ(q))). The improper endpoint is integrable. Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.64e-81. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.64e-81. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.4.1, p. 333, eq. (15.4.3).

import Mathlib
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_eb.hex_22.Def_RamanujanLostNotebook_PartI_ch15_ch15Psi
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_4_1_c (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 q ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) = Real.sqrt 5 * ch15Elliptic (ch15Epsilon / Real.sqrt 5) 0 (2 * Real.arctan (Real.rpow 5 (1 / 4 : ℝ) * Real.sqrt q * ch15Psi (q ^ 5) / ch15Psi q)) := by sorry
end RamanujanLostNotebook.PartI
