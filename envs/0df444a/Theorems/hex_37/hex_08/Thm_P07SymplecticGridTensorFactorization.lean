-- Prove2me | Theorems.hex_37.hex_08.Thm_P07SymplecticGridTensorFactorization
-- name    : P07SymplecticGridTensorFactorization
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T15:31:07.487554+00:00
-- url     : https://prove2.me/theorems/3708ad1f-5857-56bc-ab78-46b2b05cfc29
-- title:
--   A normalized isotropic symplectic grid factors as a tensor product
-- statement:
--   Let $A,B$ be vector spaces over $\mathbb F_2$, let $V=\mathbb F_2^4$, and let $\omega(x,y)=x_0y_3+x_3y_0+x_1y_2+x_2y_1$. Suppose $v:A\times B\to V$ is bilinear, $\omega(v(a,b),v(a,b'))=0$ for every fixed $a$, and $\omega(v(a,b),v(a',b))=0$ for every fixed $b$. Suppose there are $a_0,a_1\in A$ and $b_0,b_1\in B$ with $v(a_0,b_0)=e_0$, $v(a_0,b_1)=e_1$, $v(a_1,b_0)=e_2$, and $v(a_1,b_1)=e_3$ for the standard basis of $V$.
--
--   Then, for every $a,b$, writing $\alpha_0=(v(a,b_0))_0$, $\alpha_1=(v(a,b_0))_2$, $\beta_0=(v(a_0,b))_0$, and $\beta_1=(v(a_0,b))_1$, one has
--
--   $$v(a,b)=(\alpha_0\beta_0,\alpha_0\beta_1,\alpha_1\beta_0,\alpha_1\beta_1).$$
--
--   This is a structural sublemma in the P07 normal-form argument; applying it to a four-form pairing still requires the relevant quotient and normalization.
-- source:
--   P07 research event P07:v3:20261205T103030Z:01, symplectic-grid factorization step; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl

import Definitions.hex_c6.hex_fe.Def_P07SymplecticGrid

theorem P07SymplecticGridTensorFactorization {A B : Type*} [AddCommGroup A] [Module P07Segre.F2 A]
    [AddCommGroup B] [Module P07Segre.F2 B]
    (v : A →ₗ[P07Segre.F2] B →ₗ[P07Segre.F2] P07Segre.FourSpace)
    (a0 a1 : A) (b0 b1 : B)
    (h00 : v a0 b0 = ![1, 0, 0, 0])
    (h01 : v a0 b1 = ![0, 1, 0, 0])
    (h10 : v a1 b0 = ![0, 0, 1, 0])
    (h11 : v a1 b1 = ![0, 0, 0, 1])
    (hrow : ∀ a b b', P07Segre.symp (v a b) (v a b') = 0)
    (hcol : ∀ b a a', P07Segre.symp (v a b) (v a' b) = 0) :
    ∀ a b, v a b =
      ![(v a b0) 0 * (v a0 b) 0, (v a b0) 0 * (v a0 b) 1,
        (v a b0) 2 * (v a0 b) 0, (v a b0) 2 * (v a0 b) 1] := by sorry
