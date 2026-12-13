-- Prove2me | solution 2 for MeasurableEquiv.piFinSnoc_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:53:18.454361+00:00
-- url     : https://prove2.me/submissions/93aa0182-3d32-482b-9b98-712efa9b763e

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasurableEquiv
theorem solution {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)]
    (f : ∀ i, α i) :
    (piFinSnoc α).symm f = (Fin.init f, f (Fin.last n)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold piFinSnoc; try unfold symm; try unfold Fin.init; first | rfl | simp_all | ring | omega | grind | aesop)
