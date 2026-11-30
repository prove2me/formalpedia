-- Prove2me | Theorems.hex_30.hex_58.Thm_APSCounting893_Main_uniform_linear_factor_coefficient_access
-- name    : APSCounting893.Main.uniform_linear_factor_coefficient_access
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:07:52.657108+00:00
-- url     : https://prove2.me/theorems/30586758-eb80-5fef-9cd1-433a442f70a1
-- title:
--   Uniform CH coefficient access to implicit products of linear factors
-- statement:
--   Let $N(x)$ and $A(x)$ be natural numbers computed from a root word $x$ in polynomial time in binary, and let $a(x,i)$ be a uniformly polynomial-time binary point family satisfying $0\le a(x,i)\le A(x)$ for $i<N(x)$. The count $N(x)$ may therefore be exponentially large in $|x|$. Form
--   $$P_x(T)=\prod_{i<N(x)}(T+a(x,i)).$$
--   There is one natural coefficient family $B$ with bit language in the fixed counting level 1065, such that every exponent query satisfies
--   $$B(\operatorname{frame}(x)\Vert\operatorname{bits}(q))=[T^q]P_x.$$
--   There are constants $C,E$, chosen before all root words and exponents, with
--   $$\operatorname{bits}(B(w))\le 2^{C(|\operatorname{unframe}(w)|+1)^E}.$$
--   The resource bound depends only on the root word, independently of the coefficient index. All degrees, including indices beyond the polynomial degree and empty products, are included.
--
--   This is the implicit coefficient-access form of iterated polynomial multiplication needed for the linear-factor products in uniform interpolation.
-- source:
--   Derived implicit-oracle implementation of Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 2.12(5) and the Kronecker coefficient-recovery discussion, printed pp. 14–15 / PDF pp. 16–17, https://arxiv.org/pdf/2602.17904. Linear-factor products also supply interpolation basis numerators in Section 3, used by Corollary 5.13 and Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4. The level 1065 is an implementation bound.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_linear_factor_coefficient_access (N A : Word → ℕ) (a : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (B : Word → ℕ) (C E : ℕ),
      AtCHLevel 1065 (NaturalBitLanguage B) ∧
      (∀ w,(B w).bits.length ≤ 2^polyBound C E (unframe w).length) ∧
      ∀ w,B w=(∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (a (unframe w,i.val)))).coeff (ofBits (dropFrame w)) := by sorry
