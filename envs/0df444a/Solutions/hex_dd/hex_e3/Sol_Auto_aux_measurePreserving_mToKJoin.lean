-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKJoin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:29:51.684025+00:00
-- url     : https://prove2.me/submissions/2eccdfc5-cf4b-4bf3-bdc3-c4d4e4c5df96

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (aux_mToKJoin d) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have hsplit : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have hswap : MeasurePreserving
      (Prod.swap : RealVector d × ℝ → ℝ × RealVector d) volume volume := by
    change MeasurePreserving (Prod.swap : RealVector d × ℝ → ℝ × RealVector d)
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d)))
    exact aux_volume_preserving_prod_swap
      (volume : Measure (RealVector d)) (volume : Measure ℝ)
  have hjoin : MeasurePreserving e.symm volume volume := hsplit.symm e
  convert hjoin.comp hswap using 1; rfl
end Auto
