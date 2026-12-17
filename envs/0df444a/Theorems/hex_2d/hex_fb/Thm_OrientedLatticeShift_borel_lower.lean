-- Prove2me | Theorems.hex_2d.hex_fb.Thm_OrientedLatticeShift_borel_lower
-- name    : OrientedLatticeShift.borel_lower
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T05:17:36.857805+00:00
-- url     : https://prove2.me/theorems/2dfbeefd-eb7c-5b53-ba4b-ebaaeb77c129
-- title:
--   Borel colorings require at least five colors
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. An oriented $k$-coloring is a map $c:X_d\to\{0,\ldots,k-1\}$ to a discrete palette together with one irreflexive asymmetric relation $R$ on that palette such that $R(c(x),c(T_{e_i}x))$ for every $x$ and $i$. Borel means measurable for the Borel sigma-algebras on the full domain and the discrete palette. For every $d>1$, every such coloring with $c$ Borel satisfies $k\ge 5$.
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, p. 14, Proposition 6.1.

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem borel_lower (d : ℕ) (hd : 1 < d) (k : ℕ) (hc : HasBorel d k) : 5 ≤ k := by sorry

end OrientedLatticeShift
