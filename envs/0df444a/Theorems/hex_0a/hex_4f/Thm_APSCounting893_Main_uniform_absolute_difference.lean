-- Prove2me | Theorems.hex_0a.hex_4f.Thm_APSCounting893_Main_uniform_absolute_difference
-- name    : APSCounting893.Main.uniform_absolute_difference
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:26:06.413138+00:00
-- url     : https://prove2.me/theorems/0a4fc5cb-a6c4-5965-a62a-a0823f7f1d8d
-- title:
--   Uniform absolute differences of bounded implicit integers
-- statement:
--   Let $F$ have binary-bit access at counting level $j$ and a uniform exponential binary-length bound. Let $\lambda(x)$, $\rho(x)$ and a binary width $w(x)$ be computable in ordinary polynomial time, with
--   $$F(\lambda(x))<2^{w(x)},\qquad F(\rho(x))<2^{w(x)}$$
--   for every $x$. Then one family $G$ satisfies
--   $$G(1x)=F(x),\qquad G(0x)=\bigl|F(\lambda(x))-F(\rho(x))\bigr|.$$
--   It has binary-bit access at level $j+93$ and another uniform exponential binary-length bound.
--
--   The absolute value is taken after subtraction in the integers. The stored magnitude is a natural number. Keeping earlier values and controlling output height allows this magnitude operation to be used in successive layers of uniform signed or rational arithmetic.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Signed numerator magnitude operation for APS submission #893, Theorem 6.4.

import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_absolute_difference (F : Word → ℕ) (j c d : ℕ)
    (hF : AtCHLevel j (NaturalBitLanguage F))
    (hheight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (left right : Word → Word) (width : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits)
    (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hW : ComputableTidilyInPolyTime width encBits encNat)
    (hbound : ∀ x,F (left x)<2^width x ∧ F (right x)<2^width x) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+93) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::x)=((F (left x) : ℤ)-(F (right x) : ℤ)).natAbs) := by sorry
