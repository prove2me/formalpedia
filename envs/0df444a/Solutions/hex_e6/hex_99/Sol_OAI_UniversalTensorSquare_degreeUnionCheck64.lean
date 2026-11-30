-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionCheck64
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T14:11:36.748444+00:00
-- url     : https://prove2.me/submissions/9840a80e-72c4-4392-9716-091e6c11edc9

import Mathlib
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_50.hex_9d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_0
import Theorems.hex_98.hex_6d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_1
import Theorems.hex_e5.hex_ec.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_10
import Theorems.hex_43.hex_a2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_11
import Theorems.hex_c6.hex_cf.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_12
import Theorems.hex_ff.hex_38.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_13
import Theorems.hex_22.hex_21.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_14
import Theorems.hex_98.hex_e5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_15
import Theorems.hex_9d.hex_e1.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_16
import Theorems.hex_63.hex_ed.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_17
import Theorems.hex_da.hex_83.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_18
import Theorems.hex_21.hex_fe.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_19
import Theorems.hex_43.hex_78.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_2
import Theorems.hex_18.hex_95.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_20
import Theorems.hex_75.hex_59.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_21
import Theorems.hex_c4.hex_bd.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_22
import Theorems.hex_f4.hex_fa.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_23
import Theorems.hex_d2.hex_5b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_24
import Theorems.hex_13.hex_fb.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_25
import Theorems.hex_14.hex_23.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_26
import Theorems.hex_2a.hex_cc.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_27
import Theorems.hex_16.hex_23.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_28
import Theorems.hex_b2.hex_e2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_29
import Theorems.hex_58.hex_80.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_3
import Theorems.hex_95.hex_5b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_30
import Theorems.hex_26.hex_e1.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_4
import Theorems.hex_b9.hex_0c.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_5
import Theorems.hex_22.hex_bf.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_6
import Theorems.hex_51.hex_b3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_7
import Theorems.hex_1b.hex_c2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_8
import Theorems.hex_60.hex_a8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch64_9

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions64
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 64. -/

section

namespace UniversalTensorSquare

lemma degreeUnionCheck64_oai : ∀ h ≤ 30,
    checkRegionPrefixes (quickResidual 8 14 degreeQs64 degreeTree64) h 64 30 degreeHalfRegions64 [] = true := by
  intro h hh
  interval_cases h
  · exact degreeUnionBranch64_0
  · exact degreeUnionBranch64_1
  · exact degreeUnionBranch64_2
  · exact degreeUnionBranch64_3
  · exact degreeUnionBranch64_4
  · exact degreeUnionBranch64_5
  · exact degreeUnionBranch64_6
  · exact degreeUnionBranch64_7
  · exact degreeUnionBranch64_8
  · exact degreeUnionBranch64_9
  · exact degreeUnionBranch64_10
  · exact degreeUnionBranch64_11
  · exact degreeUnionBranch64_12
  · exact degreeUnionBranch64_13
  · exact degreeUnionBranch64_14
  · exact degreeUnionBranch64_15
  · exact degreeUnionBranch64_16
  · exact degreeUnionBranch64_17
  · exact degreeUnionBranch64_18
  · exact degreeUnionBranch64_19
  · exact degreeUnionBranch64_20
  · exact degreeUnionBranch64_21
  · exact degreeUnionBranch64_22
  · exact degreeUnionBranch64_23
  · exact degreeUnionBranch64_24
  · exact degreeUnionBranch64_25
  · exact degreeUnionBranch64_26
  · exact degreeUnionBranch64_27
  · exact degreeUnionBranch64_28
  · exact degreeUnionBranch64_29
  · exact degreeUnionBranch64_30

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionCheck64_oai := @OAI.UniversalTensorSquare.degreeUnionCheck64_oai
