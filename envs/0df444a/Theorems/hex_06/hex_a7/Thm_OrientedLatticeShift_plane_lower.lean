-- Prove2me | Theorems.hex_06.hex_a7.Thm_OrientedLatticeShift_plane_lower
-- name    : OrientedLatticeShift.plane_lower
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T04:01:54.100262+00:00
-- url     : https://prove2.me/theorems/06a78a29-e379-572b-a400-13e840543ac4
-- title:
--   Continuous colorings of the plane require at least seven colors
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. An oriented $k$-coloring is a map $c:X_d\to\{0,\ldots,k-1\}$ to a discrete palette together with one irreflexive asymmetric relation $R$ on that palette such that $R(c(x),c(T_{e_i}x))$ for every $x$ and $i$. For $d=2$, every such coloring with $c$ continuous satisfies $k\ge 7$.
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, p. 13, Theorem 4.5, with completion of an oriented target to a tournament.

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem plane_lower (k : ℕ) (hc : HasContinuous 2 k) : 7 ≤ k := by sorry

end OrientedLatticeShift
