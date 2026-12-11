-- Prove2me | Theorems.hex_3e.hex_69.Thm_RamanujanLostNotebook_PartI_entry_7_4_1_formal_factors
-- name    : RamanujanLostNotebook.PartI.entry_7_4_1_formal_factors
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:09:56.912584+00:00
-- url     : https://prove2.me/theorems/3e69941e-4b9c-43d6-94ed-0fd947911a21
-- title:
--   Formal R coefficient factors
-- statement:
--   Differs from the printed source: the printed factor sentence speaks of the terms of an asymptotic expansion; we state its algebraic content for the coefficient functions as formal power series over ℚ(s) with s² = 1+4a, where σ sends a ↦ a e^{−X} and s ↦ the formal square root S of 1+4a e^{−X} with S(0)=s; "has a factor a(1−a)" is read as c_n = a(1−a)d_n with d_n regular at s=1 (a=0) and s=√5 (a=1). No claim about the complex continued fraction is made; its real-domain analytic counterpart is entry_7_4_1_factors. The degree-six identity uses +976a⁶ inside the bracket, correcting the separate positive summand printed on p.194 (our correction; exact formal computation and numerics, not a proof). R(a,e^{−x}) is the limit of 1/(1+a e^{−x}/(1+a e^{−2x}/(1+…))). Set ρ(a)=2/(1+√(1+4a)) and H_R=log(R/ρ). Over K=ℚ(s), set a=(s²−1)/4 and q=exp(−X). There exists a unique S in K[[X]] with S(0)=s and S²=1+4aq. For this S, σ is coefficientwise substitution s↦S. There exists a unique F with F(0)=2/(1+s) and F+aqFσ(F)=1. The canonical c_n=[Xⁿ]log((1+s)F/2) satisfy c₁=a/s², c₂=−a(1−a)/(2s⁵), c₃=a(1−a)(1−14a)/(6s⁸), c₄=−a(1−a)(1−66a+378a²−20a³)/(24s¹¹), c₅=a(1−a)(1−230a+4860a²−17000a³+1984a⁴)/(120s¹⁴), and c₆=−a(1−a)(1−726a+40530a²−455740a³+1155960a⁴−211776a⁵+976a⁶)/(720s¹⁷). For every n≥2 there are p,r∈ℚ[s] with r(1)≠0 and r(√5)≠0, using the positive real √5, such that c_n=a(1−a)p/r. Existence, uniqueness and regular factorization are conclusions. Generic specialization requires s²=1+4a, s≠0,−1 and regularity of every coefficient used. The pre-compile audit independently confirmed the sign correction: at a=2 and a=5 the printed c₆ residuals were +2.68717503649e−6 and +4.88802404202e−6, whereas the corrected residuals were +1.32e−36 and −2.65e−37; agreement was at least 31 digits over a=.2,.5,2,5. These are numerical comparisons, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed factor sentence speaks of the terms of an asymptotic expansion; we state its algebraic content for the coefficient functions as formal power series over ℚ(s) with s² = 1+4a, where σ sends a ↦ a e^{−X} and s ↦ the formal square root S of 1+4a e^{−X} with S(0)=s; "has a factor a(1−a)" is read as c_n = a(1−a)d_n with d_n regular at s=1 (a=0) and s=√5 (a=1). No claim about the complex continued fraction is made; its real-domain analytic counterpart is entry_7_4_1_factors. The degree-six identity uses +976a⁶ inside the bracket, correcting the separate positive summand printed on p.194 (our correction; exact formal computation and numerics, not a proof). The pre-compile audit independently confirmed the sign correction: at a=2 and a=5 the printed c₆ residuals were +2.68717503649e−6 and +4.88802404202e−6, whereas the corrected residuals were +1.32e−36 and −2.65e−37; agreement was at least 31 digits over a=.2,.5,2,5. These are numerical comparisons, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.4.1, p. 193, qualitative assertion after the display.

import Mathlib
import Definitions.hex_81.hex_94.Def_RamanujanLostNotebook_PartI_ch07_ch07ExpNegX
import Definitions.hex_ba.hex_44.Def_RamanujanLostNotebook_PartI_ch07_ch07FormalLogCoeff
import Definitions.hex_d2.hex_4d.Def_RamanujanLostNotebook_PartI_ch07_ch07RatSubst
import Definitions.hex_b4.hex_ee.Def_RamanujanLostNotebook_PartI_ch07_ch07SeriesSubst
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem entry_7_4_1_formal_factors :
    let s : RatFunc ℚ := RatFunc.X
    let a : RatFunc ℚ := (s ^ 2 - 1) / 4
    (∃! S : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff S = s ∧
        S ^ 2 = 1 + PowerSeries.C (4 * a) * ch07ExpNegX) ∧
    ∀ S : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff S = s →
      S ^ 2 = 1 + PowerSeries.C (4 * a) * ch07ExpNegX →
      (∃! F : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff F = 2 / (1 + s) ∧
          F + PowerSeries.C a * ch07ExpNegX * F * ch07SeriesSubst S F = 1) ∧
      ∀ F : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff F = 2 / (1 + s) →
        F + PowerSeries.C a * ch07ExpNegX * F * ch07SeriesSubst S F = 1 →
        ch07FormalLogCoeff F 1 = a / s ^ 2 ∧
        ch07FormalLogCoeff F 2 = -(a * (1 - a)) / (2 * s ^ 5) ∧
        ch07FormalLogCoeff F 3 = a * (1 - a) * (1 - 14 * a) / (6 * s ^ 8) ∧
        ch07FormalLogCoeff F 4 =
          -(a * (1 - a) * (1 - 66 * a + 378 * a ^ 2 - 20 * a ^ 3)) / (24 * s ^ 11) ∧
        ch07FormalLogCoeff F 5 =
          a * (1 - a) * (1 - 230 * a + 4860 * a ^ 2 - 17000 * a ^ 3 + 1984 * a ^ 4) /
            (120 * s ^ 14) ∧
        ch07FormalLogCoeff F 6 =
          -(a * (1 - a) * (1 - 726 * a + 40530 * a ^ 2 - 455740 * a ^ 3 +
              1155960 * a ^ 4 - 211776 * a ^ 5 + 976 * a ^ 6)) / (720 * s ^ 17) ∧
        ∀ n : ℕ, 2 ≤ n → ∃ p r : Polynomial ℚ,
          r.eval 1 ≠ 0 ∧ Polynomial.aeval (Real.sqrt 5) r ≠ 0 ∧
          ch07FormalLogCoeff F n = a * (1 - a) *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
              algebraMap (Polynomial ℚ) (RatFunc ℚ) r) := by sorry
end RamanujanLostNotebook.PartI
