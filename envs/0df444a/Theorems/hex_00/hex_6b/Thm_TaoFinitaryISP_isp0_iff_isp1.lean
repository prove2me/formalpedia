-- Prove2me | Theorems.hex_00.hex_6b.Thm_TaoFinitaryISP_isp0_iff_isp1
-- name    : TaoFinitaryISP.isp0_iff_isp1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:03:02.082704+00:00
-- url     : https://prove2.me/theorems/006b3997-a48e-5e13-a3db-f2e76cd73294
-- title:
--   Conjectures 1, 2: ISP0 $\iff$ ISP1
-- statement:
--   ISP0 holds iff ISP1 holds: every bounded operator $T$ on every infinite-dimensional complex Hilbert space has a non-trivial closed invariant subspace iff every such $T$ has unit vectors $v,w$ with $\langle T^n v,w\rangle=0$ for all $n\ge 0$.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem (blog post, 29 June 2010), https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjectures 1 (ISP0) and 2 (ISP1) and the argument that they are equivalent

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
open scoped InnerProductSpace ENNReal NNReal

namespace TaoFinitaryISP

theorem isp0_iff_isp1 : ISP0 ↔ ISP1 := by sorry

end TaoFinitaryISP
