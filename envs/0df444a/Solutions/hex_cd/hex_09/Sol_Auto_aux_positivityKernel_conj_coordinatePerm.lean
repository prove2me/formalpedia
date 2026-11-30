-- Prove2me | solution 1 for Auto.aux_positivityKernel_conj_coordinatePerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:04.83411+00:00
-- url     : https://prove2.me/submissions/7fc4a3bf-d7aa-4468-9c9f-57c0f2b609a9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_9e.hex_8a.Thm_Auto_aux_erase_positivityCoordinatePerm
public import Theorems.hex_46.hex_3b.Thm_Auto_aux_positivityCoordinatePerm_last

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (rho : KKernel k)
    (phi : ℝ → ℝ) (i : Fin (k + 1)) (u : RealVector (k + 1) × ℝ) :
    positivityKernel k rho phi i u =
      positivityKernel k rho phi (Fin.last k)
        (aux_positivityCoordinatePerm k i u.1, u.2) := by
  unfold positivityKernel
  apply integral_congr_ae
  filter_upwards [] with q
  rw [aux_erase_positivityCoordinatePerm, aux_positivityCoordinatePerm_last]
end Auto
