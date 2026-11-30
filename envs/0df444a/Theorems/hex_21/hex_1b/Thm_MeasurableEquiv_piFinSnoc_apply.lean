-- Prove2me | Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
-- name    : MeasurableEquiv.piFinSnoc_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:38:51.136725+00:00
-- url     : https://prove2.me/theorems/211b667f-54db-41b9-a43a-da8a77fb06a4
-- title:
--   Measurable Equiv: pi Fin Snoc apply
-- statement:
--   The Measurable Equiv construction uses the pi Fin Snoc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L55-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean#L55-L58

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasurableEquiv

theorem MeasurableEquiv.piFinSnoc_apply {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)]
    (p : ((i : Fin n) → α i.castSucc) × α (Fin.last n)) :
    piFinSnoc α p = Fin.snoc p.1 p.2 := by sorry

attribute [defeq] MeasurableEquiv.piFinSnoc_apply
