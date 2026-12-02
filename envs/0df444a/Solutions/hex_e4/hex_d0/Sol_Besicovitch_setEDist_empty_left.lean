-- Prove2me | solution 1 for Besicovitch.setEDist_empty_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:56.357617+00:00
-- url     : https://prove2.me/submissions/5fecde17-a5a8-4d28-9661-fc711e4c7e5d

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
theorem _root_.solution (t : Set X) : setEDist ∅ t = ∞ := by
  simp [setEDist]
end Besicovitch
