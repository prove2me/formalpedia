-- Prove2me | Theorems.hex_3b.hex_99.Thm_APSCounting893_Main_integer_polynomial_grid_coefficient_zero_in_ch
-- name    : APSCounting893.Main.integer_polynomial_grid_coefficient_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:27:27.819444+00:00
-- url     : https://prove2.me/theorems/3b99fdb1-989c-516e-8f6a-f002a035988c
-- title:
--   Uniform modular coefficient-zero access from rational Kronecker grid values
-- statement:
--   Fix a number k of parameter variables. Suppose a natural-node oracle at one fixed Counting Hierarchy level, with uniform singly exponential bit-length bounds and positive rational-node denominators, gives the rational Kronecker grid values of an actual integer polynomial P. The radix B and grid-node addresses are computed uniformly in polynomial time from the binary input word x, the word length is at least k, and every supported exponent of P is smaller than B.
--   There is one total language L in the Counting Hierarchy such that, for every binary modulus p at least two and every packed exponent address t,
--   $$
--   L(\operatorname{pair}(\operatorname{frame}(x)\operatorname{bits}(t),\operatorname{bits}(p)))
--   \quad\Longleftrightarrow\quad
--   [X^{e(t)}]P=0\pmod p,
--   \qquad e(t)_i=\lfloor t/B^i\rfloor\bmod B.
--   $$
--   The grid values used are $P((a+1),(a+1)^B,\ldots,(a+1)^{B^{k-1}})$ over the rationals for $0\le a\le B^k$. This interface does not require distinct grid points after reduction modulo p: interpolation and exact integer recovery occur before modular reduction. It is the coefficient operation required for integer-lifted resultant polynomials over finite fields.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Corollary 5.13 (parameter-polynomial coefficient access), Lemma 6.6 (uniform composition), and Theorem 6.7, polynomial-ring cases over integers and prime fields, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904. Used in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4 and Remark 6.7, printed pp. 25–27.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.integer_polynomial_grid_coefficient_zero_in_ch
    (k : ℕ) (F : Word → ℕ) (V : Word × ℕ → Word) (B : Word → ℕ)
    (j c d : ℕ) (hBits:AtCHLevel j (NaturalBitLanguage F))
    (hHeight:∀ z,(F z).bits.length≤2^polyBound c d z.length)
    (hPositive:RationalNodeDenominatorsPositive F)
    (hV:ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hB:ComputableTidilyInPolyTime B encBits encNat) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (x : Word) (p : ℕ),2≤p → k≤x.length → 0<B x →
      ∀ P : MvPolynomial (Fin k) ℤ,
        (∀ e∈P.support,∀ i,e i<B x) →
        (∀ a : Fin ((B x)^k+1),rationalNodeValue F (V (x,a.val))=
          MvPolynomial.eval (fun i:Fin k=>((a.val:ℚ)+1)^((B x)^i.val))
            (MvPolynomial.map (Int.castRingHom ℚ) P)) →
        ∀ t : ℕ,
          (L (pairWord (frame x++t.bits) p.bits) ↔
            ((P.coeff (Finsupp.equivFunOnFinite.symm
              (fun i:Fin k=>t/(B x)^i.val%B x)):ℤ):ZMod p)=0) := by sorry
