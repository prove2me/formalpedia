-- Prove2me | Theorems.hex_0c.hex_5c.Thm_MindUpload_OpenRI_symmetricIntervalFourPrints_compatible_iff
-- name    : MindUpload.OpenRI.symmetricIntervalFourPrints_compatible_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T14:48:46.606258+00:00
-- url     : https://prove2.me/theorems/0c5cfbf6-440b-5dcb-986a-33064f4ea903
-- title:
--   Exact consistency check for four rounded fields of a symmetric confidence interval
-- statement:
--   A report prints a point estimate, a margin of error, and two endpoints. Suppose the underlying interval is symmetric, with exact center $c$, radius $r$, and endpoints $c-r$ and $c+r$. Each printed field has a known half-open rounding cell, respectively $[c_0,c_1)$, $[r_0,r_1)$, $[l_0,l_1)$ and $[u_0,u_1)$. In the intended use the lower endpoint of the radius cell is nonnegative. Find a necessary and sufficient condition for all four printed fields to come from one exact symmetric interval. Specifically define
--   $$L=\max\{c_0,l_0+r_0,(l_0+u_0)/2\},\qquad U=\min\{c_1,u_1-r_0,l_1+r_1,(l_1+u_1)/2\}.$$
--   Prove that the compatibility conditions are exactly $L<U$ and $u_0-r_1<U$. This is a reporting-consistency test under an explicit half-open rounding rule; it does not validate confidence coverage, check non-symmetric procedures, or apply to different tie conventions without adjustment.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.OpenRI

theorem symmetricIntervalFourPrints_compatible_iff
    (c₀ c₁ r₀ r₁ l₀ l₁ u₀ u₁ : ℝ)
    (hr : r₀ < r₁) (hl : l₀ < l₁) (hu : u₀ < u₁) :
    let lo := max c₀ (max (l₀ + r₀) ((l₀ + u₀) / 2))
    let hi := min c₁ (min (u₁ - r₀) (min (l₁ + r₁) ((l₁ + u₁) / 2)))
    (∃ c r : ℝ, c₀ ≤ c ∧ c < c₁ ∧ r₀ ≤ r ∧ r < r₁ ∧
      l₀ ≤ c - r ∧ c - r < l₁ ∧ u₀ ≤ c + r ∧ c + r < u₁) ↔
    lo < hi ∧ u₀ - r₁ < hi := by sorry
end MindUpload.OpenRI
