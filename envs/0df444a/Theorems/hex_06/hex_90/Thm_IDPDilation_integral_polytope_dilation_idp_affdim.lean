-- Prove2me | Theorems.hex_06.hex_90.Thm_IDPDilation_integral_polytope_dilation_idp_affdim
-- name    : IDPDilation.integral_polytope_dilation_idp_affdim
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:41:49.020664+00:00
-- url     : https://prove2.me/theorems/0690c499-6b94-50a0-9ac5-10573b43abb2
-- title:
--   An integral polytope dilated by $c\ge\dim P$ has the IDP
-- statement:
--   Let $P\subseteq\mathbb R^n$ be an integral polytope (the convex hull of finitely many points of $\mathbb Z^n$, possibly empty) of affine dimension $\dim P$, and let $c\ge\dim P$ be an integer. Then $c\cdot P$ has the integer decomposition property: for every $k\ge0$, every integer point
--
--   $$x\in k\cdot(c\cdot P)\cap\mathbb Z^n$$
--
--   is a sum $x=x_1+\dots+x_k$ of $k$ integer points $x_1,\dots,x_k\in c\cdot P$.
--
--   This is the dilation fact for lattice polytopes cited as [14] (Cox–Little–Schenck, *Toric Varieties*, Theorem 2.2.12, which gives the sharper threshold $c\ge\dim P-1$) in Ligthart's proof of Lemma 8. Since $\dim P\le n$, it contains the step 'an additional dilation with a factor of $n$ yields the IDP' (`IDPDilation.integral_polytope_dilation_idp`), with the ambient dimension replaced by the dimension of the polytope.
--
--   **Formalization Note** $\dim P$ is the platform's `affDim P`, the dimension of the vector span of $P$; integral polytopes and the IDP are the platform predicates `IntegralPolytope` and `HasIDP`.
-- source:
--   D. Cox, J. Little, H. Schenck, Toric Varieties, Theorem 2.2.12 (kP normal for k >= dim P - 1; here the weaker threshold k >= dim P), cited as [14] in K. Ligthart, Integer decomposition property and dilations, proof of Lemma 8: 'Now an additional dilation with a factor of n yields the IDP [14].'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem integral_polytope_dilation_idp_affdim {n : ℕ} (P : Set (Fin n → ℝ))
    (hP : IntegralPolytope P) (c : ℕ) (hc : affDim P ≤ c) :
    HasIDP ((c : ℝ) • P) := by
  sorry

end IDPDilation
