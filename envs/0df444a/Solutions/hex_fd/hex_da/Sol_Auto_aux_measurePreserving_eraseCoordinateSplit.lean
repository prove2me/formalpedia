-- Prove2me | solution 1 for Auto.aux_measurePreserving_eraseCoordinateSplit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:03.061222+00:00
-- url     : https://prove2.me/submissions/c04aba4b-b0e3-4273-a015-c5b0b4ac9844

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (i : Fin (k + 1)) :
    MeasurePreserving (aux_eraseCoordinateSplit k i) volume volume := by
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i)
      (volume : Measure (RealVector (k + 1))) volume := by
    simpa using
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i)
  have hswap : MeasurePreserving
      (Prod.swap : ℝ × RealVector k → RealVector k × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap (volume : Measure ℝ)
        (volume : Measure (RealVector k)))
  convert hswap.comp hsplit using 1
  funext x
  rfl
end Auto
