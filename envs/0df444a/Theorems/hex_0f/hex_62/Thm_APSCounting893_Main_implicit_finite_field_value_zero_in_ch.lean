-- Prove2me | Theorems.hex_0f.hex_62.Thm_APSCounting893_Main_implicit_finite_field_value_zero_in_ch
-- name    : APSCounting893.Main.implicit_finite_field_value_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:24:55.991239+00:00
-- url     : https://prove2.me/theorems/0f62606c-d056-5616-9197-96b4b893a9ad
-- title:
--   Uniform CH zero testing in encoded finite extensions and monic quotients
-- statement:
--   Suppose $\rho$ supplies rational pairs with positive denominators, one CH bit language and exponential coordinate bitlength. Let the coefficient count $N(x)$ and coefficient address $s(x,k)$ be computed by actual uniform polynomial-time binary machines.
--
--   There is one total language $L$ in the Counting Hierarchy with the following guarantee. Let $p$ be any binary prime, let $f\in\mathbb F_p[Z]$ be monic of positive degree, and let $R\in\mathbb Z[Z]$ satisfy
--   $$
--   \deg R<N(x),\qquad
--   \rho(s(x,k))=\operatorname{coeff}_k(R)\quad(0\le k<N(x)).
--   $$
--   Then
--   $$
--   L(\operatorname{encode}(x,p,f))
--   \iff
--   [R\bmod p]=0\text{ in }\mathbb F_p[Z]/(f).
--   $$
--   Here the input contains the framed word $x$, the binary characteristic and the length-delimited list of canonical coefficients of $f$. The polynomial $R$ is supplied through coefficient access and need not have an explicit short expansion.
--
--   When $f$ is irreducible, the quotient is the actual supported finite extension field. The statement also applies to every monic positive-degree modulus. No denominator coprimality, characteristic lower bound or separability hypothesis is required.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904: integer coefficient recovery followed by reduction modulo the characteristic and the defining polynomial of a finite extension. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The coefficient identity is linearity of monic polynomial remainder in the power basis.

import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.implicit_finite_field_value_zero_in_ch
    (rho:Word → RationalPair) (j c d:ℕ)
    (hBits:AtCHLevel j (RationalOutputBitLanguage rho))
    (hHeight:∀x,(rho x).1.natAbs.bits.length≤2^polyBound c d x.length ∧
      (rho x).2.bits.length≤2^polyBound c d x.length)
    (hPositive:∀x,0 < (rho x).2)
    (N:Word → ℕ) (source:Word × ℕ → Word)
    (hN:ComputableTidilyInPolyTime N encBits encNat)
    (hSource:ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ∃L:Language,InCountingHierarchy L ∧
      ∀(x:Word) (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)) (R:Polynomial ℤ),
        f.Monic → 0 < f.natDegree → R.natDegree < N x →
        (∀k:Fin (N x),(rho (source (x,k.val))).value=((R.coeff k.val:ℤ):ℚ)) →
        (L (pairWord x (encodeNat p++encodeList encodeNat
          ((List.range (f.natDegree+1)).map (fun k=>(f.coeff k).val)))) ↔
            AdjoinRoot.mk f (R.map (Int.castRingHom (ZMod p)))=0) := by sorry
