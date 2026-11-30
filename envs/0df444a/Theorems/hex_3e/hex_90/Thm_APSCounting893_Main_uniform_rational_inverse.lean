-- Prove2me | Theorems.hex_3e.hex_90.Thm_APSCounting893_Main_uniform_rational_inverse
-- name    : APSCounting893.Main.uniform_rational_inverse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:33.927696+00:00
-- url     : https://prove2.me/theorems/3e908ba8-aaa4-5fb7-9f66-3c550b0b06bc
-- title:
--   Uniform reciprocal of an implicit rational representation
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Let the sign, magnitude and denominator addresses $s(x),m(x),d(x)$ be computable in ordinary polynomial time. Write
--   $$r_x=\frac{(-1)^{b_x}a_x}{d_x},\qquad b_x=\operatorname{bit}_0F(s(x)),\quad a_x=F(m(x)),\quad d_x=F(d(x)).$$
--   There is one family $G$, with bit access at level $j+15$ and another uniform exponential binary-length bound, retaining $F$ and storing a reciprocal representation:
--   $$G(1x)=F(x),\quad M_x=G(00x),\quad q_x=G(010x)<2,\quad D_x=G(011x)>0,$$
--   $$\frac{(-1)^{q_x}M_x}{D_x}=r_x^{-1}.$$
--   The total rational inverse has $0^{-1}=0$. The output denominator is positive even when the input numerator vanishes. Numerator and denominator need not be reduced. This total extension agrees with the reciprocal-gate step on the source's valid nonzero inputs.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, Lemma 6.1 proof, division-gate case, Section 6.1, PDF pp. 44–45, https://arxiv.org/pdf/2602.17904. Total reciprocal operation supporting the rational arithmetic simulation for APS submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_rational_inverse (F : Word → ℕ) (sign magnitude denominator : Word → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hm : ComputableTidilyInPolyTime magnitude encBits encBits)
    (hd : ComputableTidilyInPolyTime denominator encBits encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+15) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length ≤ 2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,0<G (false::true::true::x) ∧ G (false::true::false::x)<2) ∧
      (∀ x,((-1 : ℚ)^(G (false::true::false::x))*(G (false::false::x) : ℚ))/
          (G (false::true::true::x) : ℚ)=
        ((if (F (sign x)).testBit 0 then -(F (magnitude x) : ℚ) else (F (magnitude x) : ℚ))/
          (F (denominator x) : ℚ))⁻¹) := by sorry
