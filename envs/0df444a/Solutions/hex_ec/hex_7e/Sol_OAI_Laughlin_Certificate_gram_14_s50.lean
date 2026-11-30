-- Prove2me | solution 1 for OAI.Laughlin.Certificate.gram_14_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T13:08:57.8029+00:00
-- url     : https://prove2.me/submissions/f3ca3756-3fbe-4cc8-b8fa-10081297400f

import Mathlib
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_01.hex_e5.Def_OAIQ050L010
import Theorems.hex_ff.hex_86.Thm_OAI_Laughlin_Certificate_source_gram_14_11_11_s50
import Theorems.hex_3a.hex_b7.Thm_OAI_Laughlin_Certificate_source_gram_14_11_13_s50
import Theorems.hex_22.hex_b8.Thm_OAI_Laughlin_Certificate_source_gram_14_11_1_s50
import Theorems.hex_8d.hex_ec.Thm_OAI_Laughlin_Certificate_source_gram_14_11_3_s50
import Theorems.hex_03.hex_e7.Thm_OAI_Laughlin_Certificate_source_gram_14_11_5_s50
import Theorems.hex_4a.hex_50.Thm_OAI_Laughlin_Certificate_source_gram_14_11_7_s50
import Theorems.hex_25.hex_b7.Thm_OAI_Laughlin_Certificate_source_gram_14_11_9_s50
import Theorems.hex_98.hex_51.Thm_OAI_Laughlin_Certificate_source_gram_14_13_11_s50
import Theorems.hex_64.hex_fa.Thm_OAI_Laughlin_Certificate_source_gram_14_13_13_s50
import Theorems.hex_90.hex_93.Thm_OAI_Laughlin_Certificate_source_gram_14_13_1_s50
import Theorems.hex_71.hex_93.Thm_OAI_Laughlin_Certificate_source_gram_14_13_3_s50
import Theorems.hex_06.hex_64.Thm_OAI_Laughlin_Certificate_source_gram_14_13_5_s50
import Theorems.hex_cc.hex_c7.Thm_OAI_Laughlin_Certificate_source_gram_14_13_7_s50
import Theorems.hex_ed.hex_b7.Thm_OAI_Laughlin_Certificate_source_gram_14_13_9_s50
import Theorems.hex_6e.hex_6a.Thm_OAI_Laughlin_Certificate_source_gram_14_3_13_s50
import Theorems.hex_26.hex_b7.Thm_OAI_Laughlin_Certificate_source_gram_14_3_1_s50
import Theorems.hex_7b.hex_0a.Thm_OAI_Laughlin_Certificate_source_gram_14_5_11_s50
import Theorems.hex_3b.hex_b8.Thm_OAI_Laughlin_Certificate_source_gram_14_5_13_s50
import Theorems.hex_74.hex_35.Thm_OAI_Laughlin_Certificate_source_gram_14_5_1_s50
import Theorems.hex_eb.hex_29.Thm_OAI_Laughlin_Certificate_source_gram_14_5_3_s50
import Theorems.hex_64.hex_ca.Thm_OAI_Laughlin_Certificate_source_gram_14_5_5_s50
import Theorems.hex_a6.hex_14.Thm_OAI_Laughlin_Certificate_source_gram_14_5_7_s50
import Theorems.hex_82.hex_c9.Thm_OAI_Laughlin_Certificate_source_gram_14_5_9_s50
import Theorems.hex_bb.hex_8c.Thm_OAI_Laughlin_Certificate_source_gram_14_7_11_s50
import Theorems.hex_0e.hex_4e.Thm_OAI_Laughlin_Certificate_source_gram_14_7_13_s50
import Theorems.hex_c1.hex_21.Thm_OAI_Laughlin_Certificate_source_gram_14_7_1_s50
import Theorems.hex_e6.hex_1e.Thm_OAI_Laughlin_Certificate_source_gram_14_7_3_s50
import Theorems.hex_86.hex_6a.Thm_OAI_Laughlin_Certificate_source_gram_14_7_5_s50
import Theorems.hex_03.hex_5e.Thm_OAI_Laughlin_Certificate_source_gram_14_7_7_s50
import Theorems.hex_00.hex_6b.Thm_OAI_Laughlin_Certificate_source_gram_14_7_9_s50
import Theorems.hex_42.hex_65.Thm_OAI_Laughlin_Certificate_source_gram_14_9_11_s50
import Theorems.hex_02.hex_9a.Thm_OAI_Laughlin_Certificate_source_gram_14_9_13_s50
import Theorems.hex_d0.hex_fb.Thm_OAI_Laughlin_Certificate_source_gram_14_9_1_s50
import Theorems.hex_54.hex_4a.Thm_OAI_Laughlin_Certificate_source_gram_14_9_3_s50
import Theorems.hex_2c.hex_fb.Thm_OAI_Laughlin_Certificate_source_gram_14_9_5_s50
import Theorems.hex_f3.hex_6f.Thm_OAI_Laughlin_Certificate_source_gram_14_9_7_s50
import Theorems.hex_75.hex_e9.Thm_OAI_Laughlin_Certificate_source_gram_14_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeQuadruples14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeQuadruples_14 : GramCompute.quadruples 14 = [(0,1,2,12), (0,1,3,11), (0,1,4,10), (0,1,5,9), (0,1,6,8), (0,2,3,10), (0,2,4,9), (0,2,5,8), (0,2,6,7), (0,3,4,8), (0,3,5,7), (0,4,5,6), (1,2,3,9), (1,2,4,8), (1,2,5,7), (1,3,4,7), (1,3,5,6), (2,3,4,6)] := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram01Batch14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_14_1_1 : GramCompute.ZFast 14 1 1 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_1_3 : GramCompute.ZFast 14 1 3 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_1_5 : GramCompute.ZFast 14 1 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_1_7 : GramCompute.ZFast 14 1 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_1_9 : GramCompute.ZFast 14 1 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_1_11 : GramCompute.ZFast 14 1 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_1_13 : GramCompute.ZFast 14 1 13 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram03Batch14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_14_3_3 : GramCompute.ZFast 14 3 3 = (239500800 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_3_5 : GramCompute.ZFast 14 3 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_3_7 : GramCompute.ZFast 14 3 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_3_9 : GramCompute.ZFast 14 3 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

theorem computeGram_14_3_11 : GramCompute.ZFast 14 3 11 = (-74844000 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_14]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_FastChoose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem U_eq_fast (c z T p : ℕ) : U c z T p = UFast c z T p := by
  simp only [U, UFast, Nat.choose_eq_fast_choose]

theorem V_eq_fast (r D T p j k : ℕ) : V r D T p j k = VFast r D T p j k := by
  simp only [V, VFast, U_eq_fast]

theorem L_eq_fast (D r : ℕ) (A : ℕ × ℕ × ℕ × ℕ) : L D r A = LFast D r A := by
  simp only [L, LFast, V_eq_fast]

theorem Z_eq_fast (D r s : ℕ) : Z D r s = ZFast D r s := by
  simp only [Z, ZFast, L_eq_fast]

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_NumericBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem Z_eq_gramCompute (D r s : ℕ) : Z D r s = GramCompute.ZFast D r s := by
  exact Z_eq_fast D r s

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_14_1_1 : Z 14 1 1 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_1

theorem source_gram_14_1_3 : Z 14 1 3 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_3

theorem source_gram_14_1_5 : Z 14 1 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_5

theorem source_gram_14_1_7 : Z 14 1 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_7

theorem source_gram_14_1_9 : Z 14 1 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_9

theorem source_gram_14_1_11 : Z 14 1 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_11

theorem source_gram_14_1_13 : Z 14 1 13 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_1_13

theorem source_gram_14_3_3 : Z 14 3 3 = (239500800 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_3_3

theorem source_gram_14_3_5 : Z 14 3 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_3_5

theorem source_gram_14_3_7 : Z 14 3 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_3_7

theorem source_gram_14_3_9 : Z 14 3 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_3_9

theorem source_gram_14_3_11 : Z 14 3 11 = (-74844000 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_14_3_11

theorem gram_14_s50_oai : gramRational 14 = candidateZ_14 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_gram_14_1_1
  · exact source_gram_14_1_3
  · exact source_gram_14_1_5
  · exact source_gram_14_1_7
  · exact source_gram_14_1_9
  · exact source_gram_14_1_11
  · exact source_gram_14_1_13
  · exact source_gram_14_3_1_s50
  · exact source_gram_14_3_3
  · exact source_gram_14_3_5
  · exact source_gram_14_3_7
  · exact source_gram_14_3_9
  · exact source_gram_14_3_11
  · exact source_gram_14_3_13_s50
  · exact source_gram_14_5_1_s50
  · exact source_gram_14_5_3_s50
  · exact source_gram_14_5_5_s50
  · exact source_gram_14_5_7_s50
  · exact source_gram_14_5_9_s50
  · exact source_gram_14_5_11_s50
  · exact source_gram_14_5_13_s50
  · exact source_gram_14_7_1_s50
  · exact source_gram_14_7_3_s50
  · exact source_gram_14_7_5_s50
  · exact source_gram_14_7_7_s50
  · exact source_gram_14_7_9_s50
  · exact source_gram_14_7_11_s50
  · exact source_gram_14_7_13_s50
  · exact source_gram_14_9_1_s50
  · exact source_gram_14_9_3_s50
  · exact source_gram_14_9_5_s50
  · exact source_gram_14_9_7_s50
  · exact source_gram_14_9_9_s50
  · exact source_gram_14_9_11_s50
  · exact source_gram_14_9_13_s50
  · exact source_gram_14_11_1_s50
  · exact source_gram_14_11_3_s50
  · exact source_gram_14_11_5_s50
  · exact source_gram_14_11_7_s50
  · exact source_gram_14_11_9_s50
  · exact source_gram_14_11_11_s50
  · exact source_gram_14_11_13_s50
  · exact source_gram_14_13_1_s50
  · exact source_gram_14_13_3_s50
  · exact source_gram_14_13_5_s50
  · exact source_gram_14_13_7_s50
  · exact source_gram_14_13_9_s50
  · exact source_gram_14_13_11_s50
  · exact source_gram_14_13_13_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.gram_14_s50_oai := @OAI.Laughlin.Certificate.gram_14_s50_oai
