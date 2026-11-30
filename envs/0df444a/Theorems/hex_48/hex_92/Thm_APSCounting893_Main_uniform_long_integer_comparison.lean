-- Prove2me | Theorems.hex_48.hex_92.Thm_APSCounting893_Main_uniform_long_integer_comparison
-- name    : APSCounting893.Main.uniform_long_integer_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:45.784506+00:00
-- url     : https://prove2.me/theorems/48921604-2cb8-51de-b5f5-e1281a44f3d9
-- title:
--   Uniform comparison of implicit exponential-length integers
-- statement:
--   Let $F$ be a total nonnegative-integer family with bit language in $C_jP$. Two native polynomial-time query maps $\lambda,\rho$ select the integers to compare. Suppose one fixed singly exponential bound controls their bit lengths at every query. Then a single language $A\in C_{j+6}P$ satisfies
--   $$
--   A(0x)\iff F(\lambda(x))<F(\rho(x)),\qquad
--   A(1q)\iff q\in\operatorname{Bit}(F).
--   $$
--
--   Thus comparison of the implicit integers is available at a fixed higher level while retaining the entire preceding bit language. The hierarchy level and polynomial clocks precede all queries. This applies to the integer truncations and fractional-part comparisons in the CRT reconstruction argument.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.3 and proof (comparison of approximated binary representations), p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The explicit implicit-bit implementation supports Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_long_integer_comparison (F : Word → ℕ) (j c d : ℕ)
    (hF : AtCHLevel j (NaturalBitLanguage F)) (left right : Word → Word)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hleft : ∀ x,(F (left x)).bits.length ≤ 2^polyBound c d (false::x).length)
    (hright : ∀ x,(F (right x)).bits.length ≤ 2^polyBound c d (false::x).length) :
    ∃ A : Language,AtCHLevel (j+6) A ∧
      (∀ q,A (true::q) ↔ NaturalBitLanguage F q) ∧
      (∀ x,A (false::x) ↔ F (left x)<F (right x)) := by sorry
