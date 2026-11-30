-- Prove2me | Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
-- name    : APSCounting893.Main.uniform_rational_formula_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:06:54.078823+00:00
-- url     : https://prove2.me/theorems/0829f635-a83c-5745-8836-147148d0aa4b
-- title:
--   Uniform rational formula evaluation retaining its input dictionary
-- statement:
--   Let $F$ be a natural-valued dictionary with full output bit language in $C_jP$ and a common exponential-polynomial bit-length bound. Let $f_x$ be a polynomial-time uniform family of constant-free rational formulas of one fixed depth at most $D$. For each input gate $i$, suppose polynomial-time query constructors specify magnitude, sign and positive-denominator addresses $m(x,i),s(x,i),d(x,i)$ in $F$. Its actual input value is
--   $$v_{x,i}=\frac{(-1)^{F(s(x,i))\bmod2}F(m(x,i))}{F(d(x,i))}.$$
--
--   There is one natural dictionary $G$, with full bit language in $C_{j+4+4439D}P$, positive rational-node denominators and a common exponential-polynomial bit-length bound, such that
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))=f_x((v_{x,i})_i),\qquad
--   G(1^{D+2}z)=F(z).$$
--   The formal statement gives the node encoding explicitly. Sign slots use their low bit, including when the magnitude is zero. Fan-in may be exponential.
--
--   This relative form of constant-depth arithmetic evaluation preserves all previously computed coefficient and interpolation data for later stages of the resultant construction.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Section 6.1, Lemma 6.1 and its proof, printed pp. 42–43 (PDF pp. 44–45), together with Theorem 2.12(5), printed pp. 14–15, https://arxiv.org/pdf/2602.17904. Explicit retention implements the relative arithmetic operations in this proof. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_formula_with_retained_oracle
    (F : Word → ℕ) (f : Word → ConstantFreeRationalFormula Word)
    (mag sign den : Word × Word → Word) (D j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hDen : ∀ x i,0 < F (den (x,i)))
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits encBits) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits encBits) encBits)
    (hDenQuery : ComputableTidilyInPolyTime den (encPair encBits encBits) encBits)
    (hUniform : UniformRationalFormulaFamily f) (hDepth : ∀ x,(f x).depth ≤ D) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+4+4439*D) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate D true++true::true::x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        (f x).eval (fun i=>
          (if (F (sign (x,i))).testBit 0 then -(F (mag (x,i)) : ℚ) else (F (mag (x,i)) : ℚ))/
            (F (den (x,i)) : ℚ)) := by sorry
