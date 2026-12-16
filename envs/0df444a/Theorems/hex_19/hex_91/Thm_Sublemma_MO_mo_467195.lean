-- Prove2me | Theorems.hex_19.hex_91.Thm_Sublemma_MO_mo_467195
-- name    : Sublemma.MO.mo_467195
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:18:48.620482+00:00
-- url     : https://prove2.me/theorems/1991b12b-bedc-5fe4-b8e4-51990a88e33c
-- title:
--   A ceiling formula for a rotation of the unit interval
-- statement:
--   Let $0<c<1$, $0<x\le1$ and $u_0=x$. Set $u_{n+1}=u_n+1-c$ if $u_n\le c$ and $u_{n+1}=u_n-c$ otherwise. Show $u_n=x-nc-\lceil x-nc\rceil+1$.
-- source:
--   https://mathoverflow.net/questions/467195

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_467195 : ∀ (c x : ℝ) (u : ℕ → ℝ), 0 < c → c < 1 → 0 < x → x ≤ 1 → u 0 = x →
    (∀ n, u n ≤ c → u (n + 1) = u n + (1 - c)) →
    (∀ n, c < u n → u (n + 1) = u n - c) →
    ∀ n : ℕ, u n = (x - n * c) - (⌈x - n * c⌉ : ℝ) + 1 := by sorry
end Sublemma.MO
