-- Prove2me | Theorems.hex_48.hex_79.Thm_Kyprianou_Ch10_LampertiRepair_cadlag_real_seam_concatenation
-- name    : Kyprianou.Ch10.LampertiRepair.cadlag_real_seam_concatenation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:14:27.381261+00:00
-- url     : https://prove2.me/theorems/48798136-36a5-59de-9350-75b2b862ac0c
-- title:
--   Joining a fresh càdlàg path at the exact left seam preserves path regularity
-- statement:
--   The live prefix has its prescribed left limit at the seam; the new zero-start continuation joins it without a negative jump.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.cadlag_real_seam_concatenation (f g lf lg : ℝ≥0 → ℝ) (a : ℝ≥0) (b : ℝ)
    (hF : ∀ t < a, ContinuousWithinAt f (Ici t) t)
    (hFL : ∀ t, 0 < t → t < a → Tendsto f (𝓝[<] t) (𝓝 (lf t)))
    (hFJ : ∀ t, 0 < t → t < a → lf t ≤ f t)
    (hB : Tendsto f (𝓝[<] a) (𝓝 b))
    (hG : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hGL : ∀ t, 0 < t → Tendsto g (𝓝[<] t) (𝓝 (lg t)))
    (hGJ : ∀ t, 0 < t → lg t ≤ g t) (h0 : g 0 = 0) :
    let V (t : ℝ≥0) := if t < a then f t else b + g (t-a)
    let L (t : ℝ≥0) := if t < a then lf t else if t = a then b else b + lg (t-a)
    (∀ t, ContinuousWithinAt V (Ici t) t) ∧
    ∀ t, 0 < t → Tendsto V (𝓝[<] t) (𝓝 (L t)) ∧ L t ≤ V t := by sorry
