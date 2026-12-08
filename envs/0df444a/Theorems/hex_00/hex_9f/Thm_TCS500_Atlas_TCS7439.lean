-- Prove2me | Theorems.hex_00.hex_9f.Thm_TCS500_Atlas_TCS7439
-- name    : TCS500.Atlas.TCS7439
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:16.830188+00:00
-- url     : https://prove2.me/theorems/009f6d92-15d5-5320-9161-ec6d46baaaa5
-- title:
--   Linear bound in the flatness theorem (TCS-7439)
-- statement:
--   Does a universal real constant C>0 exist such that, for every integer n≥1 and every compact convex set $K\subset\mathbb R^n$ with nonempty interior and $\operatorname{int}(K)\cap\mathbb Z^n=\varnothing$, its lattice width satisfies $w(K)\le Cn$?
--
--   The lattice is the standard integer lattice. For a nonzero integer direction $z\in\mathbb Z^n$, directional width is $\max_{x\in K}\langle z,x\rangle-\min_{x\in K}\langle z,x\rangle$; lattice width w(K) is the infimum of these widths over all nonzero integer z. Directions are not normalized to Euclidean unit length. Compactness makes the extrema finite; full dimensionality excludes empty-interior degeneracies. Integer points on the boundary are allowed. No symmetry, polyhedral representation, rationality or smoothness is assumed. C is independent of n and K. This is an existence bound, not a request to compute the smallest C.
--
--   Give a complete Lean-checked proof of a universal linear bound, or prove its negation by showing that for every C>0 some admissible dimension and body have width exceeding Cn. Improving the logarithmic factor without removing it does not settle the target.
-- source:
--   TCS-7439, Linear bound in the flatness theorem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7439. Victor Reis; Thomas Rothvoss The Subspace Flatness Conjecture and Faster Integer Programming, Flatness application; revised version available in 2026. https://arxiv.org/abs/2303.14605. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Optimization.lean (Atlas500.B.tcs7439).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS7439 :
    Atlas500.B.tcs7439 := by sorry
