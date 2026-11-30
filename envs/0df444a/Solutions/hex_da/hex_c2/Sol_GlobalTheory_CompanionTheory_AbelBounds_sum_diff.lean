-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AbelBounds.sum_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:43:52.869527+00:00
-- url     : https://prove2.me/submissions/80f549ca-b59b-4177-9c11-92fb6b772b5f

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbelBounds
namespace GlobalTheory.CompanionTheory.AbelBounds
theorem _root_.solution (a : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ range n, (a p - a (p + 1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring
end GlobalTheory.CompanionTheory.AbelBounds
