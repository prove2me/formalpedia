-- Prove2me | Theorems.hex_29.hex_09.Thm_Sublemma_MO_mo_389219
-- name    : Sublemma.MO.mo_389219
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:08.732925+00:00
-- url     : https://prove2.me/theorems/29094d1a-eb14-5d7c-a691-bd79e4edcc76
-- title:
--   A unique preimage of the origin under each iterate
-- statement:
--   For $F(x,y)=(x^2-y/5-1,x)$ on $\mathbb C^2$ and each $n\ge0$, there is exactly one point $p$ with $F^n(p)=(0,0)$.
-- source:
--   https://mathoverflow.net/questions/389219

import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable def F (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 2 - p.2 / 5 - 1, p.1)

namespace Sublemma.MO
theorem mo_389219 : ∀ n : ℕ, ∃! p : ℂ × ℂ, (F^[n]) p = (0, 0) := by sorry
end Sublemma.MO
