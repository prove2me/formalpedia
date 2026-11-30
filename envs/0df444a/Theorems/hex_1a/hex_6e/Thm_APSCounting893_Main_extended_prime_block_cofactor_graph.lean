-- Prove2me | Theorems.hex_1a.hex_6e.Thm_APSCounting893_Main_extended_prime_block_cofactor_graph
-- name    : APSCounting893.Main.extended_prime_block_cofactor_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:55.122651+00:00
-- url     : https://prove2.me/theorems/1a6e6bc8-5a3b-546f-bd2e-d507fbeb2442
-- title:
--   Uniform cofactor residues for an extended prime block
-- statement:
--   Suppose a short graph $J\in C_jP$ gives the actual cofactor residues of every consecutive odd-prime block. One short graph $R\in C_{j+4}P$ retains $J$ and supplies the actual cofactor residues for a block extended by a fresh prime:
--   $$
--   R(0\langle w,B,q,p\rangle)=C_{(A,B],q,p}\bmod p.
--   $$
--   The lower endpoint $A$ is encoded in the first field of $w$. Correctness holds for $A\le B$, every prime $p$, and either the zero extension tag or a prime $q$ outside the old block. The actual cofactor is the product of all extended-basis primes except $p$. A single uniform polynomial bounds every output length.
--
--   This adapter supplies the cofactor data required for comparisons during prime-block base extension. Its carry branch preserves the original short graph.
-- source:
--   Prime-block implementation of the cofactor computation in Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemmas 4.3–4.5 and Theorem 4.1, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.extended_prime_block_cofactor_graph (J : Word → ℕ) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage J))
    (hJ : ∀ x,(J x).bits.length ≤ polyBound e f x.length)
    (hval : ∀ z,extendedQueryBound z≤extendedQueryExtra z → (extendedQueryModulus z).Prime →
      J (false::z)=crtPrimeBlockCofactor (extendedQueryBound z) (extendedQueryExtra z) (extendedQueryModulus z)%extendedQueryModulus z) :
    ∃ (R : Word → ℕ) (a b : ℕ),AtCHLevel (j+4) (NaturalGraphLanguage R) ∧
      (∀ x,(R x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,R (true::x)=J x) ∧
      (∀ z,(ofBits (Turing.MultiTapeTM.unframe (extendedQueryWord z)))≤extendedQueryBound z → ValidCRTPrimeBlockExtra ((ofBits (Turing.MultiTapeTM.unframe (extendedQueryWord z)))) (extendedQueryBound z) (extendedQueryExtra z) →
        (extendedQueryModulus z).Prime → R (false::z)=
          crtPrimeBlockExtendedCofactor ((ofBits (Turing.MultiTapeTM.unframe (extendedQueryWord z)))) (extendedQueryBound z) (extendedQueryExtra z) (extendedQueryModulus z)%extendedQueryModulus z) := by sorry
