-- Prove2me | solution 1 for SoberonConvexBody.Cells.measurableSet_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:37.504174+00:00
-- url     : https://prove2.me/submissions/5f5b8179-97a9-4224-a78f-ab5bb953e07c

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Cells
open Set MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody.Cells
theorem _root_.solution (c : HyperplaneCfg) (s : Walsh4.Pattern) :
    MeasurableSet (cell c s) := by
  classical
  have heq : cell c s = ⋂ i : Fin 4, {x : E4 | pattern c x i = s i} := by
    ext x
    simp only [cell, Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  cases h : s i with
  | false =>
      simpa [pattern, h] using
        (isOpen_lt (show Continuous (fun x : E4 => inner Real x (c.normal i)) by
          fun_prop) continuous_const).measurableSet
  | true =>
      simpa [pattern, h, not_lt] using
        (isClosed_le continuous_const
          (show Continuous (fun x : E4 => inner Real x (c.normal i)) by
            fun_prop)).measurableSet
end SoberonConvexBody.Cells
