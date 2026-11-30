-- Prove2me | Theorems.hex_26.hex_f9.Thm_MeasureTheory_volume_preserving_piFinSnoc
-- name    : MeasureTheory.volume_preserving_piFinSnoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:23.499819+00:00
-- url     : https://prove2.me/theorems/26f947ef-58e9-4002-8c79-3d9ea84f43c0
-- title:
--   Measure Theory: volume preserving pi Fin Snoc
-- statement:
--   Last-coordinate splitting preserves product volume.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L83-L86
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L83-L86

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasureTheory

theorem MeasureTheory.volume_preserving_piFinSnoc {n : ℕ} (α : Fin (n + 1) → Type*)
    [∀ i, MeasureSpace (α i)] [∀ i, SigmaFinite (volume : Measure (α i))] :
    MeasurePreserving (MeasurableEquiv.piFinSnoc α) := by sorry
