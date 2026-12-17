-- Prove2me | Theorems.hex_21.hex_6f.Thm_OrientedLatticeShift_continuous_number
-- name    : OrientedLatticeShift.continuous_number
-- status  : Proved
-- author  : @username
-- created : 2026-12-17T05:18:48.035294+00:00
-- url     : https://prove2.me/theorems/216fc86c-846a-51ce-9130-973fd771ac05
-- title:
--   The continuous oriented chromatic number in every dimension above one
-- statement:
--   Let $X_d$ be the free part of the binary shift, consisting of all $x:\mathbb Z^d\to\{0,1\}$ with no nonzero period. Give it the product subspace topology. Write $(T_g x)(h)=x(h+g)$ and draw the arcs $x\to T_{e_i}x$ for the positive standard generators $e_i$. An oriented $k$-coloring is a map $c:X_d\to\{0,\ldots,k-1\}$ to a discrete palette together with one irreflexive asymmetric relation $R$ on that palette such that $R(c(x),c(T_{e_i}x))$ for every $x$ and $i$. For every natural $d>1$, the least $k\in\mathbb N$ admitting a continuous oriented $k$-coloring is
--   $$
--   \begin{cases}
--   7 & d=2,\\
--   8 & d\ge 3.
--   \end{cases}
--   $$
--   This includes both existence at that value and exclusion of every smaller palette.
-- source:
--   Ruijun Wang, arXiv:2607.00367v2 (2026), https://arxiv.org/abs/2607.00367v2, p. 2, Theorem 1.1 (d = 2). The continuous oriented chromatic number of the free lattice shift in dimensions at least three, unpublished computer-assisted manuscript (17 Dec 2026), Section 1, Theorem 1.1 (d ≥ 3).

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift

set_option autoImplicit false

namespace OrientedLatticeShift

theorem continuous_number (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasContinuous d k} (if d = 2 then 7 else 8) := by sorry

end OrientedLatticeShift
