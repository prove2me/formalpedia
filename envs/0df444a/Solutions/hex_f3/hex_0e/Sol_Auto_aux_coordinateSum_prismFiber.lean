-- Prove2me | solution 1 for Auto.aux_coordinateSum_prismFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:03:25.289134+00:00
-- url     : https://prove2.me/submissions/17b0f518-f5b3-4afc-953c-aff35eeeaef3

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
theorem _root_.solution {k d : ℕ} (s : ℝ) (a : RealVector k)
    (t : RealVector d) :
    coordinateSum (aux_prismFiber s a t) = s - coordinateSum a := by
  simp [coordinateSum, aux_prismFiber, Fin.sum_univ_succ]
end Auto
