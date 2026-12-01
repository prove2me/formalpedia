-- Prove2me | solution 1 for KKP.forbidden_chromaticNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:18.574336+00:00
-- url     : https://prove2.me/submissions/8abfce9e-a656-4174-9a56-2b5fdeffa70b

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution : forbiddenGraph.chromaticNumber = 4 := by
  apply le_antisymm (SimpleGraph.Colorable.chromaticNumber_le ⟨forbiddenColoring⟩)
  apply SimpleGraph.le_chromaticNumber_of_pairwise_adj
    (ι := Fin 4) (by simp) (fun i => i.castLE (by decide))
  intro i j hij
  exact ⟨(by intro h; exact hij (Fin.ext (congrArg (fun x : Fin 5 => x.val) h))), by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [Fin.val_castLE]
    omega⟩
end KKP
