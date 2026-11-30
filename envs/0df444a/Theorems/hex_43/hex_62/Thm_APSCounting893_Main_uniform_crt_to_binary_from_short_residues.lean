-- Prove2me | Theorems.hex_43.hex_62.Thm_APSCounting893_Main_uniform_crt_to_binary_from_short_residues
-- name    : APSCounting893.Main.uniform_crt_to_binary_from_short_residues
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:29.671397+00:00
-- url     : https://prove2.me/theorems/4362ec1f-7262-5864-8c1f-f61813efa708
-- title:
--   Uniform CRT-to-binary conversion from a short residue graph
-- statement:
--   Let $H$ be a natural-valued function whose graph is at counting level $j$ and whose binary output length has one fixed polynomial bound. Let $X(x)$ be any natural-valued family. Suppose a polynomial-time query map into $H$ supplies
--   $$
--   X(x)\bmod p
--   $$
--   for every word $x$ and every odd prime $p$. Suppose also that an ordinary polynomial-time computable natural number $B(x)$ satisfies $X(x)<2^{B(x)}$. Then the complete binary-bit language of $X$ is at one fixed counting level:
--   $$
--   \operatorname{Bit}(X)\in C_{j+984}P.
--   $$
--   The level increase is uniform over all inputs and bit positions. Prime counting, ranked primes, auxiliary block endpoints, and CRT basis data are constructed within the proof rather than supplied as additional computational oracles.
--
--   This is a uniform machine formulation of the CRT-to-binary conversion used in iterated integer arithmetic. The large numerical height bound and the expanded binary output need not have polynomial value; the bound itself has a polynomial-time binary representation.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Theorem 4.1 and its proof, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform finite-oracle-machine formulation for the coefficient-access proof of Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_crt_to_binary_from_short_residues (H X B : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length≤polyBound c d x.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (deltaX : Word × ℕ → Word)
    (hdX : ComputableTidilyInPolyTime deltaX (encPair encBits encNat) encBits)
    (hresX : ∀ x p,p.Prime → p≠2 → H (deltaX (x,p))=X x%p)
    (hBound : ∀ x,X x<2^B x) :
    AtCHLevel (j+984) (NaturalBitLanguage X) := by sorry
