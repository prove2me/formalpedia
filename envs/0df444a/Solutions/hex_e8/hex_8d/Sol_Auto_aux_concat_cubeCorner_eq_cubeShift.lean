-- Prove2me | solution 1 for Auto.aux_concat_cubeCorner_eq_cubeShift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:02:27.964097+00:00
-- url     : https://prove2.me/submissions/7adf99ba-7852-403f-a61f-a01c1ce745a4

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n)
    (y₀ u : RealVector k) (x : RealVector (n - k)) (h : Fin k → Fin 2) :
    concatVector n k hkn (cubeCorner (y₀, y₀ + u) h) x =
      cubeShift n k hkn h u (concatVector n k hkn y₀ x) := by
  funext i
  by_cases hi : i.1 < k
  · simp [concatVector, cubeCorner, cubeShift, cubeShiftVector, hi]
    split_ifs <;> ring
  · simp [concatVector, cubeShift, cubeShiftVector, hi]
end Auto
