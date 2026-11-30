-- Prove2me | Theorems.hex_38.hex_a8.Thm_APSCounting893_Main_crt_inverse_coordinate_data
-- name    : APSCounting893.Main.crt_inverse_coordinate_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:36:15.920129+00:00
-- url     : https://prove2.me/theorems/38a8ca04-6b5f-579b-bfa3-5330e6c897b1
-- title:
--   Uniform bounded inverse coordinates for actual CRT cofactors
-- statement:
--   Let $S_B$ be the set of odd primes at most $B$, and let
--   $$
--   C_{B,p}=\prod_{q\in S_B\setminus\{p\}}q.
--   $$
--   Suppose one total, polynomial bit-length integer family $H$ has graph in $C_jP$. Native polynomial-time query maps into this same family supply the residues $F(x)\bmod p$, the actual cofactor residues $C_{B,p}\bmod p$, and the exact indicator of $p\in S_B$. There is one total, polynomial bit-length family $K$ with
--   $$
--   \operatorname{Graph}(K)\in C_{j+11}P.
--   $$
--   It retains every value of $H$ through $K(1x)=H(x)$. On a computation query $(x,B,p)$ outside $S_B$ its value is zero. For $p\in S_B$ it is positive and encodes the three integers
--   $$
--   a=F(x)\bmod p,\qquad c=C_{B,p}\bmod p,\qquad 0\le h<p,\quad ch\equiv1\pmod p.
--   $$
--   The encoding is $a+2^W(c+2^Wh)$, where one polynomial in the query length fixes $W$ uniformly before all queries. Both polynomial resource bounds and hierarchy levels are independent of $x,B,p$.
--
--   This implements the bounded inverse stage of CRT reconstruction using the given graph alone, including the empty-basis and nonprime cases. No access to the binary digits of the long integer $F(x)$ is assumed.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, CRT cofactor inverses and proof of Lemma 4.3, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. This uniform implicit implementation supports Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.crt_inverse_coordinate_data (H F : Word → ℕ) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (deltaA : Word × ℕ → Word)
    (hdeltaA : ComputableTidilyInPolyTime deltaA (encPair encBits encNat) encBits)
    (hResidue : ∀ x p,p.Prime → H (deltaA (x,p))=F x%p)
    (hCofactor : ∀ B p,p.Prime →
      H (true::pairWord (true::false::pairWord B.bits p.bits) p.bits)=crtOddPrimeCofactor B p%p)
    (deltaP : ℕ × ℕ → Word)
    (hdeltaP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) :
    ∃ (K : Word → ℕ) (u v a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,K (true::x)=H x) ∧
      (∀ x B p,¬(p.Prime ∧ p≠2 ∧ p≤B) → K (false::pairWord x (pairWord B.bits p.bits))=0) ∧
      (∀ x B p,p.Prime → p≠2 → p≤B →
        ∃ h,h<p ∧ ((crtOddPrimeCofactor B p%p)*h)%p=1 ∧
          K (false::pairWord x (pairWord B.bits p.bits))=
            crtPack (polyBound u v (false::pairWord x (pairWord B.bits p.bits)).length)
              (F x%p) (crtOddPrimeCofactor B p%p) h ∧
          0 < K (false::pairWord x (pairWord B.bits p.bits))) := by sorry
