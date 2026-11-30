-- Prove2me | solution 1 for Auto.aux_measurePreserving_mToKJoinProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:37:01.921703+00:00
-- url     : https://prove2.me/submissions/e960fc99-4a65-48a3-aa1c-b990f299b17c

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_dd.hex_e3.Thm_Auto_aux_measurePreserving_mToKJoin

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (aux_mToKJoinProduct d) volume volume := by
  change MeasurePreserving (aux_mToKJoinProduct d)
    ((volume : Measure (RealVector (d + 1))).prod
      (volume : Measure (RealVector d × ℝ)))
    ((volume : Measure (RealVector (d + 1))).prod
      (volume : Measure (RealVector (d + 1))))
  have hprod := (MeasurePreserving.id (volume : Measure (RealVector (d + 1)))).prod
    (aux_measurePreserving_mToKJoin d)
  convert hprod using 1; rfl
end Auto
