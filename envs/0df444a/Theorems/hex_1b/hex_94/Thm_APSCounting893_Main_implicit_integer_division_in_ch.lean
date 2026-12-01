-- Prove2me | Theorems.hex_1b.hex_94.Thm_APSCounting893_Main_implicit_integer_division_in_ch
-- name    : APSCounting893.Main.implicit_integer_division_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:42:46.910743+00:00
-- url     : https://prove2.me/theorems/1b94a031-797a-5064-a1b3-e81943a389e8
-- title:
--   Implicit integer division preserves Counting Hierarchy bit access
-- statement:
--   Let F assign a natural number to each finite binary input word. Suppose its bit language is at one fixed Counting Hierarchy level and its output bit length satisfies a uniform singly exponential bound. Let u and v be actual uniform polynomial-time word transformations. Then the bit language of the total quotient family
--   $$
--   Q(x)=\left\lfloor\frac{F(u(x))}{F(v(x))}\right\rfloor
--   $$
--   belongs to the Counting Hierarchy, with the convention $Q(x)=0$ when the divisor is zero.
--
--   A bit query uses the explicit delimited encoding of the input word followed by the requested bit index. One fixed hierarchy level and one uniform machine apply to all input words. F may represent integers too long to write out in polynomial time; neither its values nor the quotient are treated as explicit polynomial-length data. This closure operation recovers integer resultant coefficients from unreduced rational representations before finite-characteristic reduction.
-- source:
--   Hesse–Allender–Mix Barrington, Uniform constant-depth threshold circuits for division and iterated multiplication, JCSS 65 (2002), 695–716, §3, preprint p. 7: geometric reciprocal reduction of division to iterated products, sums, shifts, and one comparison. https://people.cs.rutgers.edu/~allender/papers/division.pdf. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 2.12(3), Lemma 6.5, and Theorem 6.7, printed pp. 48–49 (PDF pp. 51–52), applying integer division to unreduced rational coefficient representations; https://arxiv.org/pdf/2602.17904. This isolates the CH bit-access consequence used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.implicit_integer_division_in_ch (F : Word → ℕ) (j a b : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length≤2^polyBound a b x.length)
    (num den : Word → Word)
    (hNum : ComputableTidilyInPolyTime num encBits encBits)
    (hDen : ComputableTidilyInPolyTime den encBits encBits) :
    InCountingHierarchy (NaturalBitLanguage (fun x => F (num x)/F (den x))) := by sorry
