-- Prove2me | Theorems.hex_12.hex_07.Thm_MeasureTheory_isClosed_of_mem_closedCompactCylinders
-- name    : MeasureTheory.isClosed_of_mem_closedCompactCylinders
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:00:55.824855+00:00
-- url     : https://prove2.me/theorems/12072a71-70c4-58d8-aee9-155d987e53ce
-- title:
--   Measure Theory: is Closed of mem closed Compact Cylinders
-- statement:
--   The source theorem `MeasureTheory.isClosed_of_mem_closedCompactCylinders` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/ClosedCompactCylinders.lean#L79-L82

import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/

/-!
# Kolmogorov extension theorem

Given a projective family of finite measures `P J` on the finite products `Π j : J, α j`, we
construct its projective limit, a measure on `Π i, α i`, when the spaces `α i` are
second-countable and completely pseudo-metrizable (for example Polish spaces).

## Main definitions

* `projectiveLimit P hP`: the projective limit of a projective family of finite measures.

## Main statements

* `projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular`: the content `projectiveFamilyContent hP`
  is σ-additive if the measures `P J` are inner regular with respect to compact closed sets.
* `isProjectiveLimit_projectiveLimit`: **Kolmogorov extension theorem**, `projectiveLimit P hP` is
  the projective limit of `P`.
-/


open MeasureTheory

open Set
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

theorem MeasureTheory.isClosed_of_mem_closedCompactCylinders {t : Set (Π i, X i)}
    (ht : t ∈ closedCompactCylinders X) : IsClosed t := by sorry
