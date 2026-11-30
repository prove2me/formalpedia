-- Prove2me | Theorems.hex_37.hex_8e.Thm_MeasureTheory_tendsto_zero_of_innerRegular_addContent
-- name    : MeasureTheory.tendsto_zero_of_innerRegular_addContent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:02.599488+00:00
-- url     : https://prove2.me/theorems/378e51d2-c1e2-46e8-a92a-3d8472902892
-- title:
--   Measure Theory: tendsto zero of inner Regular add Content
-- statement:
--   The source theorem `MeasureTheory.tendsto_zero_of_innerRegular_addContent` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Measure/AddContent/CompactSystem.lean#L34-L67

import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Topology.Compactness.CompactSystem

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# σ-additivity of inner regular contents

An additive content on a ring of sets which is inner regular with respect to a compact system
contained in the ring is σ-additive.

## Main statements

* `tendsto_zero_of_innerRegular_addContent`: such a content is continuous at `∅`.
* `addContent_iUnion_eq_sum_of_innerRegular`: such a content is σ-additive, if it takes finite
  values.
-/

public section

open Filter Set

open scoped ENNReal Topology

open MeasureTheory

variable {α : Type*} {C R : Set (Set α)} {s : ℕ → Set α}

theorem MeasureTheory.tendsto_zero_of_innerRegular_addContent (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hs : ∀ n, s n ∈ R) (hs_anti : Antitone s) (hs_iInter : ⋂ n, s n = ∅)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε) :
    Tendsto (fun n ↦ m (s n)) atTop (𝓝 0) := by sorry
