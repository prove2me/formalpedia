-- Prove2me | Theorems.hex_17.hex_32.Thm_APSCounting893_Main_uniform_prime_block_remainder_residues
-- name    : APSCounting893.Main.uniform_prime_block_remainder_residues
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:07.696907+00:00
-- url     : https://prove2.me/theorems/1732a32a-a23e-5555-b1fc-518b4a917a6e
-- title:
--   Uniform residues of the remainder modulo a prime block
-- statement:
--   Let $A,B$ be the bounds encoded in the first two fields of a word $w$, and let $D=\prod_{p\in S_B\setminus S_A}p$ be the actual odd-prime-block product. Suppose one short graph $H\in C_jP$ supplies prefix cofactor residues, prime indicators, and native queries for $X(w)\bmod p$ at every odd prime $p\le B$ on good words.
--
--   One short graph $C\in C_{j+125}P$ retains $H$ and supplies all prime residues of the actual remainder:
--   $$
--   C(0\langle w,p\rangle)=(X(w)\bmod D)\bmod p
--   $$
--   for every good word with $A\le B$ and every prime $p$, including two. Its polynomial output bound and hierarchy level precede all inputs. No bound on the length of $X(w)$ is assumed.
--
--   This implements the restriction and basis-extension steps for the remainder in CRT division. The good-word promise is semantic and is not queried.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, proof of Lemma 4.5 (restrict X to the divisor basis, then extend the remainder), p. 11, using Lemma 4.4, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_prime_block_remainder_residues (H X : Word → ℕ) (Good : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (deltaX : Word × ℕ → Word) (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hX : ∀ w,Good w → ∀ p ∈ crtOddPrimeModuli ((ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w)))),H (deltaX (w,p))=X w%p) :
    ∃ (C : Word → ℕ) (a b : ℕ),AtCHLevel (j+125) (NaturalGraphLanguage C) ∧
      (∀ x,(C x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,C (true::x)=H x) ∧
      (∀ w,Good w → (ofBits (Turing.MultiTapeTM.unframe w))≤(ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w))) → ∀ p,p.Prime →
        C (false::pairWord w p.bits)=(X w%crtPrimeBlockProduct ((ofBits (Turing.MultiTapeTM.unframe w))) ((ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame w)))))%p) := by sorry
