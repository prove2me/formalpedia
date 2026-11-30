-- Prove2me | Theorems.hex_32.hex_1c.Thm_APSCounting893_Main_implicit_prime_products_in_ch
-- name    : APSCounting893.Main.implicit_prime_products_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:32.712002+00:00
-- url     : https://prove2.me/theorems/321c720c-9388-5a8f-bb5b-7aa0cb5906a3
-- title:
--   Prime-residue products of implicit integers stay at a fixed counting level
-- statement:
--   Let $F$ be a total natural-number family on binary words. Suppose its binary bit language lies in counting level $j$ and fixed constants $c,d$ bound its output lengths by
--   $$
--   \operatorname{bitlength}(F(x))\le2^{c(|x|+1)^d}.
--   $$
--   For fixed $a,b$, there is one total language $L\in C_{j+43}P$ with the following property. Decode a word $u$ into an original input $x$ and a binary prime modulus $p$, and put $r=a(|x|+1)^b$. For every candidate output word $w$,
--   $$
--   L(\operatorname{frame}(u)\,w)\iff
--   \left(\prod_{i<2^r} F(\operatorname{frame}(x)\,\operatorname{lowbits}_r(i))\right)\bmod p
--   =\operatorname{value}(w).
--   $$
--   The language, hierarchy level, and polynomial clocks are uniform across all inputs, prime moduli, factor indices, and output words. Answers at nonprime moduli are unrestricted. Zero factors and modulus two are included. This gives the prime-coordinate multiplication stage needed for implicit CRT arithmetic in the resultant coefficient-access algorithm.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Step 2 and Lemma 4.1, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The relativized implicit arithmetic is used in Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.implicit_prime_products_in_ch
    (F : Word → ℕ) (j a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ L : Language,AtCHLevel (j+43) L ∧
      ∀ (base w : Word),(ofBits (Turing.MultiTapeTM.dropFrame base)).Prime →
        (L (Turing.MultiTapeTM.frame base++w) ↔
          implicitPrimeProductValue F a b base=ofBits w) := by sorry
