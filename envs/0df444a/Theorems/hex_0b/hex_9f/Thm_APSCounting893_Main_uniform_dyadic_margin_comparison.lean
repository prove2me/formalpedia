-- Prove2me | Theorems.hex_0b.hex_9f.Thm_APSCounting893_Main_uniform_dyadic_margin_comparison
-- name    : APSCounting893.Main.uniform_dyadic_margin_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:23.395129+00:00
-- url     : https://prove2.me/theorems/0b9fb2a3-a3f4-59dc-9da7-b0f8d7e506a3
-- title:
--   Uniform fractional-part margin comparison of implicit dyadic sums
-- statement:
--   Let $S$ be a total nonnegative-integer family whose bit language lies in $C_jP$. Native polynomial-time maps select two entries $S(\lambda(x)),S(\rho(x))$ and binary integers $H(x),K(x)$. One language $L\in C_{j+58}P$ decides the exact margin comparison
--   $$
--   \bigl((S(\lambda(x))+K(x))\bmod 2^{H(x)}\bigr)+K(x)
--   < (S(\rho(x))+K(x))\bmod 2^{H(x)}.
--   $$
--   The same language retains every original bit of $S$ through a fixed tagged query map. No bound on the original integers' bit lengths is required.
--
--   This is the integer form of the fractional-part comparison used after dyadic approximation in CRT reconstruction. Precision and offset are binary inputs supplied by native computations; the powers of two and the original integers are accessed implicitly.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, proof of Lemma 4.3, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Fractional parts of truncated sums of x_i h_i/m_i, with the explicit truncation margin formalized in the CRT dyadic comparison criterion. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_dyadic_margin_comparison (S : Word → ℕ) (j : ℕ)
    (hS : AtCHLevel j (NaturalBitLanguage S)) (left right : Word → Word)
    (H K : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hH : ComputableTidilyInPolyTime H encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat) :
    ∃ L : Language,AtCHLevel (j+58) L ∧
      (∀ x,L (false::x) ↔
        (S (left x)+K x)%2^H x+K x < (S (right x)+K x)%2^H x) ∧
      (∀ x k,L (true::naturalBitQuery (true::true::true::true::x) k) ↔ (S x).testBit k=true) := by sorry
