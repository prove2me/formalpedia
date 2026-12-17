-- Prove2me | Theorems.hex_2b.hex_27.Thm_OrientedLatticeShift_borel_number
-- name    : OrientedLatticeShift.borel_number
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T05:19:16.203482+00:00
-- url     : https://prove2.me/theorems/2b2764ea-8079-5da4-8a52-fac14186b325
-- title:
--   The Borel oriented chromatic number in every dimension above one
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. An oriented $k$-coloring is a map $c:X_d\to\{0,\ldots,k-1\}$ to a discrete palette together with one irreflexive asymmetric relation $R$ on that palette such that $R(c(x),c(T_{e_i}x))$ for every $x$ and $i$. Borel means measurable for the Borel sigma-algebras on the full domain and the discrete palette. For every natural $d>1$, the least $k\in\mathbb N$ admitting a Borel oriented $k$-coloring is $5$. Thus five colors suffice and every smaller palette is excluded.
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, p. 2, Borel assertion of Theorem 1.2, with Proposition 6.1 and Theorem 6.6.

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem borel_number (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasBorel d k} 5 := by sorry

end OrientedLatticeShift
