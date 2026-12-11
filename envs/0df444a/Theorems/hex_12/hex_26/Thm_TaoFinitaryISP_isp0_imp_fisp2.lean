-- Prove2me | Theorems.hex_12.hex_26.Thm_TaoFinitaryISP_isp0_imp_fisp2
-- name    : TaoFinitaryISP.isp0_imp_fisp2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:12:23.78405+00:00
-- url     : https://prove2.me/theorems/12266616-5750-599d-9362-bcfa7aff315f
-- title:
--   Conjecture 9: ISP0 $\Rightarrow$ FISP2
-- statement:
--   ISP0 implies FISP2 (Conjecture 9 of the post): for every growth function $F$, every $\varepsilon>0$ and every 1-band-limited contraction $T$ of $\ell^2(\mathbf N)$ there are $N>0$ and unit vectors $v,w$ with $\sum_{j\ge N}|v_j|^2\le\varepsilon^2$, $\sum_{j\ge N}|w_j|^2\le\varepsilon^2$ and $|\langle T^nv,w\rangle|\le 1/F(N)$ for $0\le n\le F(N)$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 9 (FISP2)

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem isp0_imp_fisp2 : ISP0 → FISP2 := by sorry

end TaoFinitaryISP
