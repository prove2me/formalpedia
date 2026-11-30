-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:48:36.308325+00:00
-- url     : https://prove2.me/submissions/70ed177e-4cdc-448f-b138-73da24e39957

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_1f.hex_c0.Thm_Auto_aux_measurePreserving_mToKReassociate_volume
public import Theorems.hex_a6.hex_ec.Thm_Auto_aux_measurePreserving_mToKSumShear_volume
public import Theorems.hex_ed.hex_1d.Thm_Auto_aux_measurePreserving_mToKJoinProduct
public import Theorems.hex_74.hex_d1.Thm_Auto_aux_measurePreserving_mToKAdd

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (aux_mToKFactor d) volume volume := by
  exact (aux_measurePreserving_mToKAdd d).comp
    ((aux_measurePreserving_mToKJoinProduct d).comp
      ((aux_measurePreserving_mToKSumShear_volume (d + 1)).comp
        (aux_measurePreserving_mToKReassociate_volume (d + 1))))
end Auto
