-- Prove2me | Theorems.hex_10.hex_5b.Thm_APSCounting893_Main_finite_extension_grid_coefficient_zero_in_ch
-- name    : APSCounting893.Main.finite_extension_grid_coefficient_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:32:57.359148+00:00
-- url     : https://prove2.me/theorems/105bfa79-c171-55c8-b627-b551d70e3200
-- title:
--   Uniform CH coefficient-zero access over finite extensions from rational integer lifts
-- statement:
--   Fix the number $k$ of auxiliary variables. Let $P\in\mathbb Z[Z,U_1,\ldots,U_k]$ have every exponent below a positive binary radix $B(x)$. Suppose one uniform CH bit oracle of exponentially bounded height supplies the exact rational values of $P$ on the integer Kronecker grid
--   $$
--   (Z,U_1,\ldots,U_k)=
--   \bigl(a+1,(a+1)^{B(x)},\ldots,(a+1)^{B(x)^k}\bigr),
--   \qquad 0\le a\le B(x)^{k+1},
--   $$
--   through polynomial-time indexed addresses. The number of variables is bounded by the actual input word length.
--
--   There is one total language $L$ in the Counting Hierarchy which, for every binary prime $p$, monic positive-degree polynomial $f\in\mathbb F_p[Z]$ and packed auxiliary exponent $e$, tests whether the coefficient of $U^e$ vanishes after reducing the integer coefficients modulo $p$ and sending $Z$ to its actual residue class in $\mathbb F_p[Z]/(f)$.
--
--   Writing
--   $$
--   e_i=\left\lfloor t/B(x)^i\right\rfloor\bmod B(x)
--   \quad(0\le i<k),
--   $$
--   the query encodes the grid-input word $x$, the binary packed index $t$, the characteristic and the canonical defining-polynomial coefficient list. The language agrees exactly with
--   $$
--   [U^e]\,P\bigl(\overline Z,U_1,\ldots,U_k\bigr)=0
--   \quad\text{in }\mathbb F_p[Z]/(f).
--   $$
--
--   For irreducible $f$ this is coefficient-zero access in the actual finite extension field. There is no lower bound on the characteristic, no separability assumption and no coprime-denominator promise. Interpolation and exact integer coefficient recovery occur before finite-field reduction.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), together with Corollary 5.13 and Lemma 6.6, https://arxiv.org/pdf/2602.17904: rational access to integer lifts, multivariate coefficient recovery, and reduction in power-basis finite extensions. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7 and Theorem 6.4 and Lemma 6.5, printed pp. 26–27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the finite-extension coefficient-access backend for the actual lifted polynomial, not an assumed APS or resultant-factorization oracle.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.finite_extension_grid_coefficient_zero_in_ch
    (k:ℕ) (F:Word → ℕ) (V:Word × ℕ → Word) (B:Word → ℕ)
    (j c d:ℕ) (hBits:AtCHLevel j (NaturalBitLanguage F))
    (hHeight:∀z,(F z).bits.length≤2^polyBound c d z.length)
    (hPositive:RationalNodeDenominatorsPositive F)
    (hV:ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hB:ComputableTidilyInPolyTime B encBits encNat) :
    ∃L:Language,InCountingHierarchy L ∧
      ∀(x:Word) (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        ∀P:MvPolynomial (Fin (k+1)) ℤ,
          k+1≤x.length → 0 < B x →
          (∀e∈P.support,∀i,e i < B x) →
          (∀a:Fin ((B x)^(k+1)+1),rationalNodeValue F (V (x,a.val))=
            MvPolynomial.eval (fun i:Fin (k+1)=>((a.val:ℚ)+1)^((B x)^i.val))
              (MvPolynomial.map (Int.castRingHom ℚ) P)) →
          ∀t:ℕ,
            (L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val)))) ↔
              (MvPolynomial.map
                ((AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
                (MvPolynomial.optionEquivRight ℤ (Fin k)
                  (MvPolynomial.rename (_root_.finSuccEquiv k) P))).coeff
                    (Finsupp.equivFunOnFinite.symm (fun i:Fin k=>t/(B x)^i.val%B x))=0) := by sorry
