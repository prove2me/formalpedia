-- Prove2me | Theorems.hex_3b.hex_40.Thm_IDPDilation_rational_polytope_dilation_idp
-- name    : IDPDilation.rational_polytope_dilation_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:39:58.704629+00:00
-- url     : https://prove2.me/theorems/3b40bdfa-7635-54a3-8cbe-c5ded49cbafa
-- title:
--   Every rational polytope has a dilation with the IDP
-- statement:
--   Let $P=\operatorname{conv}(V)\subseteq\mathbb R^n$ be a rational polytope, the convex hull of a finite set $V\subseteq\mathbb Q^n$ of rational points. Then there is a positive integer $M$ such that the dilation $M\cdot P$ has the integer decomposition property.
--
--   This is the remark in Section 2.1 of Ligthart: 'It is well-known that a rational polyhedron that has the IDP must be integral and that a $z$-dilation of an $n$-dimensional integral polyhedron has the IDP for any positive integer $z\ge n-1$. See Theorem 2.2.12 in [14]. Therefore, there exists a dilation for any rational polyhedron so that the resulting dilated polyhedron has the IDP.' It is stated here for rational polytopes. The witness is $M=(n+1)D$, where $D$ is a common denominator of the coordinates of $V$.
--
--   **Formalization Note** The rational points are cast coordinatewise to $\mathbb R^n$; the IDP is the platform predicate `HasIDP`.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), Section 2.1, p. 6: 'a z-dilation of an n-dimensional integral polyhedron has the IDP for any positive integer z >= n − 1. See Theorem 2.2.12 in [14]. Therefore, there exists a dilation for any rational polyhedron so that the resulting dilated polyhedron has the IDP.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem rational_polytope_dilation_idp {n : ℕ} (V : Finset (Fin n → ℚ)) :
    ∃ M : ℕ, 0 < M ∧
      HasIDP ((M : ℝ) • convexHull ℝ ((fun v : Fin n → ℚ => fun j => ((v j : ℚ) : ℝ)) ''
        (V : Set (Fin n → ℚ)))) := by
  sorry

end IDPDilation
