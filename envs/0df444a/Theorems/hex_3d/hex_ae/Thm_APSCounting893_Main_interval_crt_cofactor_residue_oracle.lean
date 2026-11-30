-- Prove2me | Theorems.hex_3d.hex_ae.Thm_APSCounting893_Main_interval_crt_cofactor_residue_oracle
-- name    : APSCounting893.Main.interval_crt_cofactor_residue_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:08.051615+00:00
-- url     : https://prove2.me/theorems/3dae6195-b529-5b47-9b47-31e12aa6e175
-- title:
--   Uniform residue access for prime-block cofactors
-- statement:
--   Let a short integer graph $H\in C_jP$ provide prime-membership indicators and the actual cofactor residues for odd-prime prefixes. There is one short integer graph $J\in C_{j+14}P$ retaining every value of $H$ and returning, for all $A\le B$ and every prime $p$,
--   $$
--   J(0\langle w,A,B,p\rangle)
--   =\left(\prod_{r\in(S_B\setminus S_A)\setminus\{p\}}r\right)\bmod p.
--   $$
--   Here $S_T$ denotes the odd primes at most $T$, and the unused first header word does not affect this value. The graph returns zero on its computational branch for every nonprime modulus. Its polynomial output bound and counting level are fixed before the input.
--
--   This gives actual prime-block cofactor residues for the basis changes and division steps of the CRT arithmetic construction. Both prefix products omit the test prime, so the construction also covers primes below the interval.
-- source:
--   Uniform implementation of prime-block inverse and basis components in Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.5 and Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; used in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM
open scoped BigOperators

theorem APSCounting893.Main.interval_crt_cofactor_residue_oracle (H : Word → ℕ) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) :
    ∃ (J : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+14) (NaturalGraphLanguage J) ∧
      (∀ x,(J x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,J (true::x)=H x) ∧
      (∀ z,¬(extendedQueryModulus z).Prime → J (false::z)=0) ∧
      (∀ z,extendedQueryBound z≤extendedQueryExtra z → (extendedQueryModulus z).Prime →
        J (false::z)=(∏ r ∈ (crtOddPrimeModuli (extendedQueryExtra z) \ crtOddPrimeModuli (extendedQueryBound z)).erase (extendedQueryModulus z),r)%extendedQueryModulus z) := by sorry
