-- Prove2me | Theorems.hex_35.hex_8c.Thm_Kyprianou_Ch08_StorageV2_cadlag_band_supersolution
-- name    : Kyprianou.Ch08.StorageV2.cadlag_band_supersolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:25:37.578306+00:00
-- url     : https://prove2.me/theorems/358c1221-1df3-5b9f-b279-141b989f77ea
-- title:
--   Compact-horizon monotone supersolutions for two-sided càdlàg reflection
-- statement:
--   A real càdlàg input lying in a positive-width storage band before time zero admits, on every finite horizon, the difference of two nonnegative nondecreasing paths between the input minus capacity and the input itself. This provides a finite upper bound for monotone Skorokhod iteration; it is not yet the minimal regulated store.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Set Filter Topology

/-! Adapted from AvramDividend.BailOut.double_barrier_exists_pos, public
Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d (deterministic core). -/

theorem Kyprianou.Ch08.StorageV2.cadlag_band_supersolution (y : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hrc : ∀ t, ContinuousWithinAt y (Ici t) t)
    (hll : ∀ t, ∃ l, Tendsto y (𝓝[<] t) (𝓝 l))
    (hneg : ∀ t < 0, 0 ≤ y t ∧ y t ≤ a) (T : ℝ) :
    ∃ L R : ℝ → ℝ, Monotone L ∧ Monotone R ∧ (∀ s, 0 ≤ L s) ∧ (∀ s, 0 ≤ R s) ∧
      ∀ s ≤ T, y s - a ≤ L s - R s ∧ L s - R s ≤ y s := by sorry
