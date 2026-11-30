-- Prove2me | Theorems.hex_48.hex_ba.Thm_APSCounting893_Main_linear_factor_coefficients_with_retained_oracle
-- name    : APSCounting893.Main.linear_factor_coefficients_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:56:40.459478+00:00
-- url     : https://prove2.me/theorems/48ba743d-0343-55a5-afb4-4b526c0ebe82
-- title:
--   Linear-factor coefficient access retaining an ambient oracle
-- statement:
--   Let $F$ be a natural-valued oracle whose full output bit language belongs to $C_jP$, with one exponential-polynomial bound on output bit lengths. Let $N(x)$ and $A(x)$ and the indexed points $a(x,i)$ be computable in polynomial time from binary inputs, with $a(x,i)\le A(x)$ whenever $i<N(x)$.
--
--   There is a single natural-valued oracle $H$, with full bit language in $C_{j+1067}P$, such that
--   $$H(1x)=F(x),\qquad
--   H(0w)=[T^k]\prod_{i=0}^{N(x)-1}(T+a(x,i)),\quad
--   x=\operatorname{unframe}(w),\quad k=\operatorname{ofBits}(\operatorname{dropFrame}(w)).$$
--   All outputs of $H$ have a common exponential-polynomial bit-length bound. Moreover, the coefficient branch has such a bound depending only on $|x|$, independently of the coefficient index $k$.
--
--   The retained branch allows coefficient extraction and subsequent arithmetic to share one oracle containing the previously available data. This implements the product-coefficient step used in the source's interpolation construction.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Theorem 2.12(5), printed pp. 14–15 (PDF pp. 16–17), and Lemmas 3.1–3.3, printed pp. 16–20 (PDF pp. 18–22), https://arxiv.org/pdf/2602.17904. The ambient-oracle branch is an explicit implementation of the relative arithmetic operations used in that interpolation proof. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.linear_factor_coefficients_with_retained_oracle
    (F N A : Word → ℕ) (a : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ha : ComputableTidilyInPolyTime a (encPair encBits encNat) encNat)
    (hBound : ∀ x i,i < N x → a (x,i) ≤ A x) :
    ∃ (H : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+1067) (NaturalBitLanguage H) ∧
      (∀ x,(H x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,H (true::x)=F x) ∧
      (∀ w,(H (false::w)).bits.length ≤ 2^polyBound C E (unframe w).length) ∧
      ∀ w,H (false::w)=(∏ i : Fin (N (unframe w)),
        (Polynomial.X+Polynomial.C (a (unframe w,i.val)))).coeff (ofBits (dropFrame w)) := by sorry
