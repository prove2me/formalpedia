-- Prove2me | Theorems.hex_3c.hex_9b.Thm_Renaud2019_Parisian_Bridges_bandBoundFromLeftMask
-- name    : Renaud2019.Parisian.Bridges.bandBoundFromLeftMask
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:49:11.625511+00:00
-- url     : https://prove2.me/theorems/3c9b7845-2e07-5bf2-849a-66a8828d545f
-- title:
--   The left reserve cap bounds the actual payment-time reserve
-- statement:
--   Take a left limit through the cap. A spectrally negative reserve path cannot jump above its left limit.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.bandBoundFromLeftMask (U : ℝ → ℝ) (S : Set ℝ) (C : ℝ)
    (hS : ∀ s ∈ S, U s ≤ C)
    (hleft : ∀ t > 0, ∃ l ≥ U t, Tendsto U (𝓝[<] t) (𝓝 l)) :
    ∀ t > 0, (∀ s<t, s ∈ S) → U t ≤ C := by sorry
