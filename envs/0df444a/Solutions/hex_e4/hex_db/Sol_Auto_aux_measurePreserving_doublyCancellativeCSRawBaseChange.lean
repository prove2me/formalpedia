-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeCSRawBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:09:30.399829+00:00
-- url     : https://prove2.me/submissions/3e9d32b9-a5be-4b20-a467-336548688b49

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_68.hex_be.Thm_Auto_aux_measurePreserving_singlyCancellativeBaseChangeGeneral

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSRawBaseChange k) volume volume := by
  change MeasurePreserving
    (Prod.map (aux_singlyCancellativeBaseChangeGeneral (k + 1 + 1) (k + 1))
      (id : ℝ → ℝ)) volume volume
  simpa only [Measure.volume_eq_prod, id_eq] using
    (aux_measurePreserving_singlyCancellativeBaseChangeGeneral (k + 1 + 1) (k + 1)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
end Auto
