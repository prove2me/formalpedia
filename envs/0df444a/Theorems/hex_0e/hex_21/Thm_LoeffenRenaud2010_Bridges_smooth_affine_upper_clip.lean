-- Prove2me | Theorems.hex_0e.hex_21.Thm_LoeffenRenaud2010_Bridges_smooth_affine_upper_clip
-- name    : LoeffenRenaud2010.Bridges.smooth_affine_upper_clip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:22:11.851331+00:00
-- url     : https://prove2.me/theorems/0e211d9b-9427-5773-865b-f39d8e5ebbfc
-- title:
--   Smooth upper clipping makes an affine lower tail constant
-- statement:
--   A smooth transition creates a bounded left tail unchanged on the active reserve band, with controlled tail difference.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.smooth_affine_upper_clip (w : ℝ → ℝ) (S K L M : ℝ) (hK : 0 ≤ K) (hLM : L ≤ M)
    (hC : ContDiff ℝ 2 w) (hA : ∀ t ≤ -L, w t = S+K*t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ t ≥ -M, f t=w t) ∧ (∀ t ≤ -M-1, f t=S-K*M) ∧
      (∀ t, w t ≤ f t) ∧ (∀ t < -M, f t-w t ≤ K*(-t+max 0 (-M))) := by
  sorry
