-- Prove2me | solution 1 for Auto.aux_positivityFullCoordinatePerm_prismPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:34:03.739127+00:00
-- url     : https://prove2.me/submissions/27d0d8b4-92f2-454c-b4d8-1eca83d34187

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c1.hex_f1.Thm_Auto_aux_positivityFullCoordinatePerm_concatVector
public import Theorems.hex_35.hex_00.Thm_Auto_aux_positivityCoordinatePerm_cubeCorner

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) (h : Fin (k + 1) → Fin 2)
    (j : Fin (n - (k + 1) + 1)) :
    aux_positivityFullCoordinatePerm n k hkn i
      (prismPoint (n := n) (k := k + 1) (by omega) hkn y x h j) =
      prismPoint (n := n) (k := k + 1) (by omega) hkn
        (aux_positivityCoordinatePerm k i y.1, aux_positivityCoordinatePerm k i y.2) x
        (aux_positivityCubeEquiv k i h) j := by
  unfold prismPoint
  rw [aux_positivityFullCoordinatePerm_concatVector]
  rw [aux_positivityCoordinatePerm_cubeCorner]
end Auto
