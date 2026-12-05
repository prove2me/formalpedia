-- Prove2me | Theorems.hex_2f.hex_7c.Thm_Kyprianou_Ch08_StageB_announcedWeakStrictFromStoppedValuesV1
-- name    : Kyprianou.Ch08.StageB.announcedWeakStrictFromStoppedValuesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:44:54.544259+00:00
-- url     : https://prove2.me/theorems/2f7ca9e5-2d34-58e0-8e32-d0ea41b8f40a
-- title:
--   Weak and strict upper passage via announcing lower barriers
-- statement:
--   Weak and strict upper passage agree if the stopped values at increasing lower barriers converge at the finite limiting stop and the process immediately crosses upward there upon contact.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.announcedWeakStrictFromStoppedValuesV1 (f : ℝ≥0 → ℝ) (a : ℝ) (b : ℕ → ℝ)
    (hba : ∀ n, b n < a) (hblim : Tendsto b atTop (𝓝 a)) :
    let X := fun (s : ℝ≥0) (_ : Unit) => f s
    let L := fun n => tauPlus X (b n) ()
    let T := ⨆ n, L n
    (∀ s : ℝ≥0, ∀ tn : ℕ → ℝ≥0, T = (s : WithTop ℝ≥0) →
      (∀ n, L n = (tn n : WithTop ℝ≥0)) →
      Tendsto (fun n => f (tn n)) atTop (𝓝 (f s))) →
    (∀ (n : ℕ) (t : ℝ≥0), L n = (t : WithTop ℝ≥0) → b n ≤ f t) →
    (∀ s : ℝ≥0, T = (s : WithTop ℝ≥0) → a ≤ f s →
      ∀ v > s, ∃ u : ℝ≥0, s < u ∧ u < v ∧ a < f u) →
    tauWeakAbove X a () = tauPlus X a () := by sorry
