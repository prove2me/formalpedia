-- Prove2me | Theorems.hex_0a.hex_9b.Thm_Sublemma_MO_mo_120545
-- name    : Sublemma.MO.mo_120545
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:39.599692+00:00
-- url     : https://prove2.me/theorems/0a9b7764-4d1e-5b7a-a3af-9e3503129b76
-- title:
--   Clearing denominators in a sum of two fractions
-- statement:
--   For real $a,b,c,d,u,v,x$ with $a+bx\ne0$ and $c+dx\ne0$,
--
--   $$
--   \frac{u}{a+bx}+\frac{v}{c+dx}=0\iff u(c+dx)+v(a+bx)=0.
--   $$
-- source:
--   https://mathoverflow.net/questions/120545

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_120545 : ∀ a b c d u v x : ℝ, a+b*x ≠ 0 → c+d*x ≠ 0 →
    (u/(a+b*x) + v/(c+d*x) = 0 ↔ u*(c+d*x)+v*(a+b*x) = 0) := by sorry
end Sublemma.MO
