-- Prove2me | Theorems.hex_33.hex_f2.Thm_IDPDilation_zero_matrix_idp
-- name    : IDPDilation.zero_matrix_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:04.641362+00:00
-- url     : https://prove2.me/theorems/33f22eb1-2e43-5ce3-9991-cc9d84b45cee
-- title:
--   Zero matrices have the IDP after any dilation
-- statement:
--   Let $m,n,M\ge0$ be integers, let $0\in\mathbb Z^{m\times n}$ be the zero matrix and let $b\in\mathbb Z^m$. Then the dilated polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0}:\ 0\cdot x=b\}$$
--
--   has the integer decomposition property. That is, for every $k\in\mathbb Z_{\ge0}$, every integer point of its $k$-th dilate is a sum of $k$ integer points of the polyhedron itself. In other words, the class of zero matrices has the IDP after an $M$-dilation for every $M$.
--
--   In the proof of Corollary 13 of Ligthart (IDP for matrices of bounded dual treedepth), this is the base case that disposes of zero blocks. A block-diagonal matrix is split into blocks, and 'each of these $D_i$ is either a zero matrix, which has the IDP after any dilation, or can be written in the form (4) with $r=1$'.
--
--   **Formalization Note** The IDP is the platform predicate `HasIDP` (dilation by $k$ as a pointwise scalar multiple of a set, also for $k=0$). The polyhedron is written with the constraint matrix explicitly equal to $0$; it is the nonnegative orthant when $b=0$ and empty otherwise.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Corollary 13, p. 13: 'By considering a decomposition of the form (4) of A with a maximal number of blocks n (of nonzero dimensions), each of these D_i is either a zero matrix, which has the IDP after any dilation, or can be written in the form (4) with r = 1.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem zero_matrix_idp (m n M : ℕ) (b : Fin m → ℤ) :
    HasIDP ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (((0 : Matrix (Fin m) (Fin n) ℤ) i j : ℤ) : ℝ) * x j) = castVec b}) := by
  sorry

end IDPDilation
