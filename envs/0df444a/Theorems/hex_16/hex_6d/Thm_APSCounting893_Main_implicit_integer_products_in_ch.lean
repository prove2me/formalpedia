-- Prove2me | Theorems.hex_16.hex_6d.Thm_APSCounting893_Main_implicit_integer_products_in_ch
-- name    : APSCounting893.Main.implicit_integer_products_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:42:03.793635+00:00
-- url     : https://prove2.me/theorems/166dd313-0e9c-4e64-93ff-38dd48f47632
-- title:
--   Binary bits of exponentially many implicit integer factors stay in CH
-- statement:
--   Let $F$ be a natural-valued function whose binary-bit language is at counting level $j$. Assume that the binary length of $F(y)$ is at most $2^{c(|y|+1)^d}$ for fixed natural constants $c,d$. For fixed $a,b$, set $r(x)=a(|x|+1)^b$ and define
--   $$
--   P(x)=\prod_{0\le i<2^{r(x)}}F\bigl(\operatorname{frame}(x)\operatorname{lowbits}_{r(x)}(i)\bigr).
--   $$
--   Then
--   $$
--   \operatorname{Bit}(P)\in C_{j+1061}P.
--   $$
--   The product also has a uniform exponential bound on its binary length, with the explicit constants displayed in the formal statement.
--
--   The index word has exactly $r(x)$ low-order binary digits, including leading zeros. Thus the theorem supports exponentially many implicitly addressed factors without expanding their binary outputs. The product's new height bound permits the result to be used again at later fixed arithmetic depths.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Theorem 4.1 and Corollary 4.1, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform exponential-length bit-access implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.implicit_integer_products_in_ch (F : Word → ℕ) (j a b c d : ℕ)
    (hF : ∀ x,(F x).bits.length≤2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    let P : Word → ℕ := fun x =>
      ∏ i : Fin (2^polyBound a b x.length),
        F (Turing.MultiTapeTM.frame x++Cslib.BitString.lowBits (polyBound a b x.length) i.val)
    AtCHLevel (j+1061) (NaturalBitLanguage P) ∧
      ∀ x,(P x).bits.length≤
        2^polyBound (a+c*(a+4)^d+1) (max b ((b+1)*d)) x.length := by sorry
