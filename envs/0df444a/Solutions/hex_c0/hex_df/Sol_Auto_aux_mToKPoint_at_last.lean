-- Prove2me | solution 1 for Auto.aux_mToKPoint_at_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:56:34.453879+00:00
-- url     : https://prove2.me/submissions/a33174fc-d527-4ff0-8caa-884e9823dfd8

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_e1.hex_f1.Thm_Auto_aux_coordinateSum_lastCases


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (z : RealVector (d + 2) × ℝ) (q : ℝ) (r : RealVector d) :
    ((mToKPoint (d + 2) (by omega) z
        ((aux_lastFibreEquiv d z.2).symm (q, r))).1 (Fin.last (d + 1)),
      (mToKPoint (d + 2) (by omega) z
        ((aux_lastFibreEquiv d z.2).symm (q, r))).2 (Fin.last (d + 1))) =
      (z.1 (Fin.last (d + 1)) + q, q) := by
  have hp : ((aux_lastFibreEquiv d z.2).symm (q, r) : RealVector ((d + 2) - 1)) =
      (Fin.lastCases (z.2 - coordinateSum r - q) (fun j => r j) :
        RealVector ((d + 2) - 1)) := rfl
  have hlastBig : lastIndex (d + 2) (by omega) = Fin.last (d + 1) := Fin.ext rfl
  rw [hp]
  simp [mToKPoint, hlastBig, aux_coordinateSum_lastCases]
  constructor <;> ring
end Auto
