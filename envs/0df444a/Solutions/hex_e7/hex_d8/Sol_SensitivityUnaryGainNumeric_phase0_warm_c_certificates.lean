-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.phase0_warm_c_certificates
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:17:33.884885+00:00
-- url     : https://prove2.me/submissions/e8e3bbf3-f63e-47f3-b64e-fcba6ab4d575

import Definitions.hex_c9.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LiteralProfileData
import Definitions.hex_ae.hex_e6.Def_Sensitivity214439_Phase0_Solutions_LocalNumericRecurrence
import Definitions.hex_75.hex_9f.Def_Sensitivity214439_Phase0_Solutions_UnaryGainFast
import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Theorems.hex_31.hex_f8.Thm_SensitivityUnaryGainNumeric_phase0_c_0_6
import Theorems.hex_43.hex_32.Thm_SensitivityUnaryGainNumeric_phase0_c_0_10
import Theorems.hex_12.hex_5d.Thm_SensitivityUnaryGainNumeric_phase0_c_0_11
import Theorems.hex_9a.hex_bf.Thm_SensitivityUnaryGainNumeric_phase0_c_1_6
import Theorems.hex_7a.hex_09.Thm_SensitivityUnaryGainNumeric_phase0_c_1_7
import Theorems.hex_99.hex_92.Thm_SensitivityUnaryGainNumeric_phase0_c_1_8
import Theorems.hex_17.hex_2f.Thm_SensitivityUnaryGainNumeric_phase0_c_1_9
import Theorems.hex_71.hex_88.Thm_SensitivityUnaryGainNumeric_phase0_c_1_10
import Theorems.hex_5f.hex_e2.Thm_SensitivityUnaryGainNumeric_phase0_c_1_11
import Theorems.hex_74.hex_56.Thm_SensitivityUnaryGainNumeric_phase0_c_2_5
import Theorems.hex_29.hex_18.Thm_SensitivityUnaryGainNumeric_phase0_c_2_6
import Theorems.hex_de.hex_d6.Thm_SensitivityUnaryGainNumeric_phase0_c_2_7
import Theorems.hex_d0.hex_3b.Thm_SensitivityUnaryGainNumeric_phase0_c_2_8
import Theorems.hex_e6.hex_c0.Thm_SensitivityUnaryGainNumeric_phase0_c_2_9
import Theorems.hex_c4.hex_ce.Thm_SensitivityUnaryGainNumeric_phase0_c_2_10
import Theorems.hex_7d.hex_01.Thm_SensitivityUnaryGainNumeric_phase0_c_2_11
import Theorems.hex_73.hex_43.Thm_SensitivityUnaryGainNumeric_phase0_c_3_6
import Theorems.hex_0e.hex_af.Thm_SensitivityUnaryGainNumeric_phase0_c_3_7
import Theorems.hex_c9.hex_69.Thm_SensitivityUnaryGainNumeric_phase0_c_3_8
import Theorems.hex_66.hex_5c.Thm_SensitivityUnaryGainNumeric_phase0_c_3_9
import Theorems.hex_78.hex_ca.Thm_SensitivityUnaryGainNumeric_phase0_c_3_10
import Theorems.hex_ba.hex_05.Thm_SensitivityUnaryGainNumeric_phase0_c_3_11
import Theorems.hex_74.hex_40.Thm_SensitivityUnaryGainNumeric_phase0_c_4_6
import Theorems.hex_1f.hex_9d.Thm_SensitivityUnaryGainNumeric_phase0_c_4_7
import Theorems.hex_9d.hex_4a.Thm_SensitivityUnaryGainNumeric_phase0_c_4_8
import Theorems.hex_2c.hex_06.Thm_SensitivityUnaryGainNumeric_phase0_c_4_9
import Theorems.hex_72.hex_6f.Thm_SensitivityUnaryGainNumeric_phase0_c_4_10
import Theorems.hex_6a.hex_04.Thm_SensitivityUnaryGainNumeric_phase0_c_4_11
import Theorems.hex_5d.hex_a3.Thm_SensitivityUnaryGainNumeric_phase0_c_5_6
import Theorems.hex_24.hex_9b.Thm_SensitivityUnaryGainNumeric_phase0_c_5_7
import Theorems.hex_79.hex_f3.Thm_SensitivityUnaryGainNumeric_phase0_c_5_8
import Theorems.hex_53.hex_42.Thm_SensitivityUnaryGainNumeric_phase0_c_5_9
import Theorems.hex_6a.hex_6c.Thm_SensitivityUnaryGainNumeric_phase0_c_5_10
import Theorems.hex_de.hex_53.Thm_SensitivityUnaryGainNumeric_phase0_c_5_11
import Theorems.hex_2e.hex_d8.Thm_SensitivityUnaryGainNumeric_phase0_c_6_6
import Theorems.hex_1d.hex_bc.Thm_SensitivityUnaryGainNumeric_phase0_c_6_8
import Theorems.hex_24.hex_5e.Thm_SensitivityUnaryGainNumeric_phase0_c_6_9
import Theorems.hex_9a.hex_70.Thm_SensitivityUnaryGainNumeric_phase0_c_6_10
import Theorems.hex_75.hex_a0.Thm_SensitivityUnaryGainNumeric_phase0_c_6_11
import Theorems.hex_87.hex_f0.Thm_SensitivityUnaryGainNumeric_phase0_c_7_8
import Theorems.hex_a8.hex_9d.Thm_SensitivityUnaryGainNumeric_phase0_c_7_10
import Theorems.hex_da.hex_b4.Thm_SensitivityUnaryGainNumeric_phase0_c_7_11
import Theorems.hex_a2.hex_0d.Thm_SensitivityUnaryGainNumeric_phase0_c_8_8
import Theorems.hex_89.hex_16.Thm_SensitivityUnaryGainNumeric_phase0_c_8_9
import Theorems.hex_36.hex_15.Thm_SensitivityUnaryGainNumeric_phase0_c_8_10
import Theorems.hex_9e.hex_e9.Thm_SensitivityUnaryGainNumeric_phase0_c_8_11
import Theorems.hex_d0.hex_79.Thm_SensitivityUnaryGainNumeric_phase0_c_9_10
import Theorems.hex_c2.hex_9d.Thm_SensitivityUnaryGainNumeric_phase0_c_9_11
import Theorems.hex_7e.hex_2a.Thm_SensitivityUnaryGainNumeric_phase0_c_10_10
import Theorems.hex_b6.hex_76.Thm_SensitivityUnaryGainNumeric_phase0_c_10_11

open SensitivityUnaryGainNumeric
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem miss_0_5 : warmCheckFast phase0 SensitivityLiteralRay.rayData 0 5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 0 5) = true := by decide +kernel

theorem miss_1_5 : warmCheckFast phase0 SensitivityLiteralRay.rayData 1 5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 1 5) = true := by decide +kernel

theorem miss_3_5 : warmCheckFast phase0 SensitivityLiteralRay.rayData 3 5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 3 5) = true := by decide +kernel

theorem miss_4_5 : warmCheckFast phase0 SensitivityLiteralRay.rayData 4 5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 4 5) = true := by decide +kernel

theorem miss_5_5 : warmCheckFast phase0 SensitivityLiteralRay.rayData 5 5
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 5 5) = true := by decide +kernel

theorem miss_0_7 : warmCheckFast phase0 SensitivityLiteralRay.rayData 0 7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 0 7) = true := by decide +kernel

theorem miss_6_7 : warmCheckFast phase0 SensitivityLiteralRay.rayData 6 7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 6 7) = true := by decide +kernel

theorem miss_7_7 : warmCheckFast phase0 SensitivityLiteralRay.rayData 7 7
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 7 7) = true := by decide +kernel

theorem miss_0_8 : warmCheckFast phase0 SensitivityLiteralRay.rayData 0 8
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 0 8) = true := by decide +kernel

theorem miss_0_9 : warmCheckFast phase0 SensitivityLiteralRay.rayData 0 9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 0 9) = true := by decide +kernel

theorem miss_7_9 : warmCheckFast phase0 SensitivityLiteralRay.rayData 7 9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 7 9) = true := by decide +kernel

theorem miss_9_9 : warmCheckFast phase0 SensitivityLiteralRay.rayData 9 9
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 9 9) = true := by decide +kernel

theorem miss_11_11 : warmCheckFast phase0 SensitivityLiteralRay.rayData 11 11
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 11 11) = true := by decide +kernel

theorem solution (i j : Fin 12) (hij : i ≤ j) (hj : 5 ≤ j.val) :
    warmCheckFast phase0 SensitivityLiteralRay.rayData i j
      (SensitivityLocalNumeric.entry SensitivityLiteralRay.image0Data 3 i.val j.val) = true := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  simp only [Fin.mk_le_mk] at hij
  simp only at hj
  interval_cases b <;> (try omega) <;> interval_cases a <;> (try omega)
  · exact miss_0_5
  · exact miss_1_5
  · exact phase0_c_2_5
  · exact miss_3_5
  · exact miss_4_5
  · exact miss_5_5
  · exact phase0_c_0_6
  · exact phase0_c_1_6
  · exact phase0_c_2_6
  · exact phase0_c_3_6
  · exact phase0_c_4_6
  · exact phase0_c_5_6
  · exact phase0_c_6_6
  · exact miss_0_7
  · exact phase0_c_1_7
  · exact phase0_c_2_7
  · exact phase0_c_3_7
  · exact phase0_c_4_7
  · exact phase0_c_5_7
  · exact miss_6_7
  · exact miss_7_7
  · exact miss_0_8
  · exact phase0_c_1_8
  · exact phase0_c_2_8
  · exact phase0_c_3_8
  · exact phase0_c_4_8
  · exact phase0_c_5_8
  · exact phase0_c_6_8
  · exact phase0_c_7_8
  · exact phase0_c_8_8
  · exact miss_0_9
  · exact phase0_c_1_9
  · exact phase0_c_2_9
  · exact phase0_c_3_9
  · exact phase0_c_4_9
  · exact phase0_c_5_9
  · exact phase0_c_6_9
  · exact miss_7_9
  · exact phase0_c_8_9
  · exact miss_9_9
  · exact phase0_c_0_10
  · exact phase0_c_1_10
  · exact phase0_c_2_10
  · exact phase0_c_3_10
  · exact phase0_c_4_10
  · exact phase0_c_5_10
  · exact phase0_c_6_10
  · exact phase0_c_7_10
  · exact phase0_c_8_10
  · exact phase0_c_9_10
  · exact phase0_c_10_10
  · exact phase0_c_0_11
  · exact phase0_c_1_11
  · exact phase0_c_2_11
  · exact phase0_c_3_11
  · exact phase0_c_4_11
  · exact phase0_c_5_11
  · exact phase0_c_6_11
  · exact phase0_c_7_11
  · exact phase0_c_8_11
  · exact phase0_c_9_11
  · exact phase0_c_10_11
  · exact miss_11_11
