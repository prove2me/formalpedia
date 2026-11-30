-- Prove2me | Theorems.hex_24.hex_8e.Thm_APSCounting893_Main_univariate_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.univariate_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:54:05.031128+00:00
-- url     : https://prove2.me/theorems/248e6813-c82c-51d6-8335-d387d63a996e
-- title:
--   Uniform coefficient recovery retaining the existing rational oracle
-- statement:
--   Let $F$ be a natural-number oracle whose bit language lies at counting level $j$, with an exponential representation-height bound in its input length. Assume its rational-node denominators are positive. Let the degree bound $N(x)$, requested coefficient index $E(x)$, and grid-value addresses $V(x,a)$ be computed uniformly by finite polynomial-time machines on their binary inputs.
--
--   There is one natural-number oracle $G$, with a uniform exponential height bound and positive rational-node denominators, such that
--   $$\operatorname{Bits}(G)\in C_{j+9951}P,\qquad
--   G(1^6x)=F(x).$$
--   For every input word $x$ and actual rational polynomial $p$ satisfying
--   $$\deg p\le N(x),\qquad
--   \operatorname{value}_F(V(x,a))=p(a+1)\quad(0\le a\le N(x)),$$
--   the designated output node of $G$ represents exactly
--   $$[T^{E(x)}]p(T).$$
--
--   The fixed hierarchy increase includes the uniform interpolation-weight construction and the finite weighted sum. The retained prefix permits subsequent constructions to query the original values as well as the recovered coefficients.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.2 (uniform univariate interpolation), printed pp. 18–19 (PDF pp. 20–21), Lemmas 3.5–3.6 (product coefficients and inverse interpolation matrix), printed pp. 21–23 (PDF pp. 23–25), and Lemma 6.1 (simulation of fixed-depth rational arithmetic in the counting hierarchy), printed pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904. The explicit fixed hierarchy increase and retained oracle are implementation details of this formal composition. Supports the coefficient interpolations in AGS Lemmas 5.11–5.13 used by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.Degree.Defs
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.univariate_coefficient_access_with_retained_oracle
    (F : Word → ℕ) (V : Word × ℕ → Word) (N E : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+9951) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ (x : Word) (p : Polynomial ℚ),p.natDegree ≤ N x →
        (∀ t : Fin (N x+1),rationalNodeValue F (V (x,t.val))=p.eval ((t.val : ℚ)+1)) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=p.coeff (E x) := by sorry
