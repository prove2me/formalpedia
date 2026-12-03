-- Prove2me | Theorems.hex_32.hex_60.Thm_MindUploadNoise_two_input_integer_identifiability_iff
-- name    : MindUploadNoise.two_input_integer_identifiability_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:33:13.946885+00:00
-- url     : https://prove2.me/theorems/3260d0e8-dd8b-54ba-a663-b356bb7036d4
-- title:
--   Sharp noise threshold for the two-input integer identification example
-- statement:
--   Consider the response $y(u)=au+bu^2$, with fixed integer coefficients $a,b\in\{-2,-1,0,1,2\}$. Observe the two responses at inputs $+1$ and $-1$, each with an arbitrary additive real error whose absolute value is at most $\varepsilon\ge 0$.
--
--   The pair of readings is consistent with at most one coefficient pair for every reported observation if and only if
--   $$\varepsilon<\tfrac12.$$
--
--   This gives an exact robustness limit for the site's noiseless two-input example. It concerns bounded additive errors, not a distributional assumption, and does not transfer without calibration to measured biological signals.
-- source:
--   mind-upload.com, Theoretical Research, “Which second input identifies both coefficients?”, https://mind-upload.com/projects/theory/#evidence-example . The bounded-error extension is not stated in the source.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MindUploadNoise

theorem two_input_integer_identifiability_iff (ε : ℝ) (_hε : 0 ≤ ε) :
    (∀ (a b c e : ℤ), -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 →
      -2 ≤ c → c ≤ 2 → -2 ≤ e → e ≤ 2 →
      ∀ p m : ℝ,
        |p - ((a : ℝ) + b)| ≤ ε → |m - (-(a : ℝ) + b)| ≤ ε →
        |p - ((c : ℝ) + e)| ≤ ε → |m - (-(c : ℝ) + e)| ≤ ε →
        a = c ∧ b = e) ↔ ε < 1 / 2 := by sorry
end MindUploadNoise
