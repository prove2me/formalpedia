-- Prove2me | Theorems.hex_23.hex_9d.Thm_XerothNullConeClock_jt_capped_clock_strictMonoOn
-- name    : XerothNullConeClock.jt_capped_clock_strictMonoOn
-- status  : Proved
-- author  : @Xeroth
-- created : 2026-11-28T23:27:17.104045+00:00
-- url     : https://prove2.me/theorems/239d02b2-7022-54f1-9247-7fece1dc722e
-- title:
--   Strict increase of the capped JT clock with slice length
-- statement:
--   For a positive AdS radius $L$ and a cap fraction $0<\epsilon<1$, the clock on the capped Jackiw–Teitelboim slice increases strictly with the nonnegative slice length $w$. Substitute the cap length $\epsilon w/2$ into the affine clock formula. This checks the monotonicity assertion after the displayed formula.
-- source:
--   V. Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Section 2.1, p. 6, Eq. (2.4c) and following text, https://arxiv.org/html/2611.34924v1#S2.E4

import Mathlib

theorem XerothNullConeClock.jt_capped_clock_strictMonoOn (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (fun w : ℝ =>
      let x := w / (2 * L)
      L * ((Real.sinh x - Real.sinh (ε * x)) / Real.cosh (ε * x)))
      (Set.Ici 0) := by sorry
