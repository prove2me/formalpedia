-- Prove2me | Theorems.hex_47.hex_b2.Thm_RefractedLevy2010_Bridges_genericOutwardBarrierSequence
-- name    : RefractedLevy2010.Bridges.genericOutwardBarrierSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:08.755922+00:00
-- url     : https://prove2.me/theorems/47b27f8b-7580-510b-a80e-7379bf232273
-- title:
--   Choose paired outward barriers avoiding two countable exceptional sets
-- statement:
--   Choose paired outward barriers avoiding two countable exceptional sets.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open Filter Set
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.genericOutwardBarrierSequence (Bₗ Bᵤ : Set ℝ) (hₗ : Bₗ.Countable) (hᵤ : Bᵤ.Countable)
    (l a : ℝ) : ∃ ε : ℕ → ℝ, StrictAnti ε ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n,0<ε n ∧ l-ε n ∉ Bₗ ∧ a+ε n ∉ Bᵤ  := by sorry
