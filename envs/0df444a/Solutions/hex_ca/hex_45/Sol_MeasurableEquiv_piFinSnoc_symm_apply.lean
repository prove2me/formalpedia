-- Prove2me | solution 1 for MeasurableEquiv.piFinSnoc_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:39:21.836639+00:00
-- url     : https://prove2.me/submissions/a5687019-0301-42f6-8420-857d413cce5d

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasurableEquiv
namespace MeasurableEquiv
theorem _root_.solution {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)]
    (f : ∀ i, α i) :
    (piFinSnoc α).symm f = (Fin.init f, f (Fin.last n)) :=
  rfl
end MeasurableEquiv
