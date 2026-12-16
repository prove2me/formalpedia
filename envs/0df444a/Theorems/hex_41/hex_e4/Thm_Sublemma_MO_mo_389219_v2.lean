-- Prove2me | Theorems.hex_41.hex_e4.Thm_Sublemma_MO_mo_389219_v2
-- name    : Sublemma.MO.mo_389219_v2
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:01.568492+00:00
-- url     : https://prove2.me/theorems/41e47307-ac37-59cf-879a-427c6f5249e4
-- title:
--   A unique preimage of the origin under each iterate
-- statement:
--   For $F(x,y)=(x^2-y/5-1,x)$ on $\mathbb C^2$ and each $n\ge0$, there is exactly one point $p$ with $F^n(p)=(0,0)$.
-- source:
--   https://mathoverflow.net/questions/389219

import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Definitions.hex_c4.hex_21.Def_Sublemma_Defs_mo_389219

set_option autoImplicit false

open Sublemma.Defs.mo_389219

namespace Sublemma.MO
theorem mo_389219_v2 : ∀ n : ℕ, ∃! p : ℂ × ℂ, (F^[n]) p = (0, 0) := by sorry
end Sublemma.MO
