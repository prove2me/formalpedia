-- Prove2me | solution 1 for OAI.SKRatio.Certificate.Data.J4K11.checks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T00:15:37.065312+00:00
-- url     : https://prove2.me/submissions/a39ac018-683c-4ea7-93f7-2cb0067732b2

import Mathlib
import Definitions.hex_6b.hex_ce.Def_OAIQ024S011
import Definitions.hex_b5.hex_a1.Def_OAIQ024S016
import Theorems.hex_84.hex_09.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_14
import Theorems.hex_33.hex_ce.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_15
import Theorems.hex_60.hex_26.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_16
import Theorems.hex_31.hex_d9.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_17
import Theorems.hex_c2.hex_35.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_18
import Theorems.hex_a9.hex_60.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_19
import Theorems.hex_23.hex_3f.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_20
import Theorems.hex_f2.hex_b3.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_21
import Theorems.hex_6a.hex_1b.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_22
import Theorems.hex_a6.hex_83.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_23
import Theorems.hex_2e.hex_2e.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_24
import Theorems.hex_fb.hex_b0.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_25
import Theorems.hex_dd.hex_f5.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_26
import Theorems.hex_4a.hex_66.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_27
import Theorems.hex_4c.hex_07.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_28
import Theorems.hex_78.hex_e4.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_29
import Theorems.hex_a1.hex_f7.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_30
import Theorems.hex_70.hex_85.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_31
import Theorems.hex_06.hex_39.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_32
import Theorems.hex_fe.hex_ee.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_33
import Theorems.hex_76.hex_6a.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_34
import Theorems.hex_e1.hex_38.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_35
import Theorems.hex_2e.hex_02.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_36
import Theorems.hex_2c.hex_65.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_37
import Theorems.hex_0d.hex_64.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_38
import Theorems.hex_b7.hex_10.Thm_OAI_SKRatio_Certificate_Data_J4K11_check_39

section
-- module Solutions.OAIQ024_SK.SKRatio_Certificates_ScalarDataJ4K11
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Real MeasureTheory
namespace SKRatio.Certificate.Data.J4K11

lemma check_0 : expression.check (-10+(0:ℚ)*(10*(1/20))) (1/20) 10 (blocks 0) = true := by decide +kernel
lemma check_1 : expression.check (-10+(1:ℚ)*(10*(1/20))) (1/20) 10 (blocks 1) = true := by decide +kernel
lemma check_2 : expression.check (-10+(2:ℚ)*(10*(1/20))) (1/20) 10 (blocks 2) = true := by decide +kernel
lemma check_3 : expression.check (-10+(3:ℚ)*(10*(1/20))) (1/20) 10 (blocks 3) = true := by decide +kernel
lemma check_4 : expression.check (-10+(4:ℚ)*(10*(1/20))) (1/20) 10 (blocks 4) = true := by decide +kernel
lemma check_5 : expression.check (-10+(5:ℚ)*(10*(1/20))) (1/20) 10 (blocks 5) = true := by decide +kernel
lemma check_6 : expression.check (-10+(6:ℚ)*(10*(1/20))) (1/20) 10 (blocks 6) = true := by decide +kernel
lemma check_7 : expression.check (-10+(7:ℚ)*(10*(1/20))) (1/20) 10 (blocks 7) = true := by decide +kernel
lemma check_8 : expression.check (-10+(8:ℚ)*(10*(1/20))) (1/20) 10 (blocks 8) = true := by decide +kernel
lemma check_9 : expression.check (-10+(9:ℚ)*(10*(1/20))) (1/20) 10 (blocks 9) = true := by decide +kernel
lemma check_10 : expression.check (-10+(10:ℚ)*(10*(1/20))) (1/20) 10 (blocks 10) = true := by decide +kernel
lemma check_11 : expression.check (-10+(11:ℚ)*(10*(1/20))) (1/20) 10 (blocks 11) = true := by decide +kernel
lemma check_12 : expression.check (-10+(12:ℚ)*(10*(1/20))) (1/20) 10 (blocks 12) = true := by decide +kernel
lemma check_13 : expression.check (-10+(13:ℚ)*(10*(1/20))) (1/20) 10 (blocks 13) = true := by decide +kernel

lemma checks_oai (i : ℕ) (hi : i < 40) :
    expression.check (-10+(i:ℚ)*(10*(1/20))) (1/20) 10 (blocks i) = true := by
  interval_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39

end SKRatio.Certificate.Data.J4K11

end

end OAI
end

theorem solution : type_of% @OAI.SKRatio.Certificate.Data.J4K11.checks_oai := @OAI.SKRatio.Certificate.Data.J4K11.checks_oai
