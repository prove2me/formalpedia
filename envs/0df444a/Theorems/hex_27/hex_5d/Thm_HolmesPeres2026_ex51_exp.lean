-- Prove2me | Theorems.hex_27.hex_5d.Thm_HolmesPeres2026_ex51_exp
-- name    : HolmesPeres2026.ex51_exp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:35:15.497414+00:00
-- url     : https://prove2.me/theorems/275d30d2-fdcd-5984-94a3-9b5213b5fb0a
-- title:
--   Example 5.1: $E_A[\tau_L(q)]=q+2+1/q$
-- statement:
--   For the alternating chain with $L=(3,1)$ started at $A$ and $0<q\le1$: $E_A[\tau_L(q)]=q+2+1/q$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), Section 5.1

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem ex51_exp {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    expCover (lazy alt q) 0 ![3, 1] = q + 2 + 1 / q := by sorry

end HolmesPeres2026
