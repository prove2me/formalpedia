-- Prove2me | Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
-- name    : Noba2021.Bridges.reflectionFirstExitClip
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:54:49.33769+00:00
-- url     : https://prove2.me/theorems/227e2b56-f116-54ac-8310-d91e1bc7c5c6
-- title:
--   Reflection before and at the first band exit
-- statement:
--   There is no earlier cash; the exit reserve is exactly clipped.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_74.hex_f5.Thm_Noba2021_Bridges_bandContainedPrefixNoCash
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Mathlib
open MeasureTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.reflectionFirstExitClip (Y : ℝ → ℝ) (a t : ℝ) (hY : PathHyp Y a)
    (L R : StieltjesFunction ℝ)
    (hL0 : ∀ s < 0, L s = 0) (hR0 : ∀ s < 0, R s = 0)
    (hband : ∀ s, Y s-L s+R s ∈ Icc 0 a)
    (hL : L.measure {s | Y s-L s+R s < a} = 0)
    (hR : R.measure {s | 0 < Y s-L s+R s} = 0)
    (hbefore : ∀ s < t, Y s ∈ Icc 0 a) :
    (∀ s < t, L s = 0 ∧ R s = 0) ∧
    L t = max 0 (Y t-a) ∧ R t = max 0 (-Y t) ∧
      Y t-L t+R t = min a (max 0 (Y t)) := by sorry
