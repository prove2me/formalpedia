-- Prove2me | solution 1 for OAI.Laughlin.Certificate.gram_16_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-01T13:10:34.589814+00:00
-- url     : https://prove2.me/submissions/8cb56536-3e02-4ddf-b284-6af342e0799f

import Mathlib
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_01.hex_e5.Def_OAIQ050L010
import Theorems.hex_9e.hex_4c.Thm_OAI_Laughlin_Certificate_source_gram_16_11_11_s50
import Theorems.hex_4b.hex_ed.Thm_OAI_Laughlin_Certificate_source_gram_16_11_13_s50
import Theorems.hex_b5.hex_f4.Thm_OAI_Laughlin_Certificate_source_gram_16_11_15_s50
import Theorems.hex_7f.hex_06.Thm_OAI_Laughlin_Certificate_source_gram_16_11_1_s50
import Theorems.hex_65.hex_20.Thm_OAI_Laughlin_Certificate_source_gram_16_11_3_s50
import Theorems.hex_7d.hex_ce.Thm_OAI_Laughlin_Certificate_source_gram_16_11_5_s50
import Theorems.hex_41.hex_de.Thm_OAI_Laughlin_Certificate_source_gram_16_11_7_s50
import Theorems.hex_0a.hex_68.Thm_OAI_Laughlin_Certificate_source_gram_16_11_9_s50
import Theorems.hex_66.hex_2c.Thm_OAI_Laughlin_Certificate_source_gram_16_13_11_s50
import Theorems.hex_17.hex_1d.Thm_OAI_Laughlin_Certificate_source_gram_16_13_13_s50
import Theorems.hex_6a.hex_ab.Thm_OAI_Laughlin_Certificate_source_gram_16_13_15_s50
import Theorems.hex_dd.hex_3f.Thm_OAI_Laughlin_Certificate_source_gram_16_13_1_s50
import Theorems.hex_de.hex_7c.Thm_OAI_Laughlin_Certificate_source_gram_16_13_3_s50
import Theorems.hex_1e.hex_d2.Thm_OAI_Laughlin_Certificate_source_gram_16_13_5_s50
import Theorems.hex_c3.hex_3e.Thm_OAI_Laughlin_Certificate_source_gram_16_13_7_s50
import Theorems.hex_33.hex_b5.Thm_OAI_Laughlin_Certificate_source_gram_16_13_9_s50
import Theorems.hex_69.hex_79.Thm_OAI_Laughlin_Certificate_source_gram_16_15_11_s50
import Theorems.hex_35.hex_5f.Thm_OAI_Laughlin_Certificate_source_gram_16_15_13_s50
import Theorems.hex_b4.hex_a1.Thm_OAI_Laughlin_Certificate_source_gram_16_15_15_s50
import Theorems.hex_37.hex_39.Thm_OAI_Laughlin_Certificate_source_gram_16_15_1_s50
import Theorems.hex_f1.hex_5b.Thm_OAI_Laughlin_Certificate_source_gram_16_15_3_s50
import Theorems.hex_d8.hex_61.Thm_OAI_Laughlin_Certificate_source_gram_16_15_5_s50
import Theorems.hex_08.hex_7c.Thm_OAI_Laughlin_Certificate_source_gram_16_15_7_s50
import Theorems.hex_7e.hex_76.Thm_OAI_Laughlin_Certificate_source_gram_16_15_9_s50
import Theorems.hex_64.hex_18.Thm_OAI_Laughlin_Certificate_source_gram_16_3_15_s50
import Theorems.hex_35.hex_71.Thm_OAI_Laughlin_Certificate_source_gram_16_3_1_s50
import Theorems.hex_50.hex_f9.Thm_OAI_Laughlin_Certificate_source_gram_16_5_11_s50
import Theorems.hex_43.hex_26.Thm_OAI_Laughlin_Certificate_source_gram_16_5_13_s50
import Theorems.hex_4f.hex_12.Thm_OAI_Laughlin_Certificate_source_gram_16_5_15_s50
import Theorems.hex_5d.hex_32.Thm_OAI_Laughlin_Certificate_source_gram_16_5_1_s50
import Theorems.hex_92.hex_3c.Thm_OAI_Laughlin_Certificate_source_gram_16_5_3_s50
import Theorems.hex_a4.hex_e7.Thm_OAI_Laughlin_Certificate_source_gram_16_5_5_s50
import Theorems.hex_35.hex_ad.Thm_OAI_Laughlin_Certificate_source_gram_16_5_7_s50
import Theorems.hex_04.hex_04.Thm_OAI_Laughlin_Certificate_source_gram_16_5_9_s50
import Theorems.hex_3d.hex_55.Thm_OAI_Laughlin_Certificate_source_gram_16_7_11_s50
import Theorems.hex_78.hex_c3.Thm_OAI_Laughlin_Certificate_source_gram_16_7_13_s50
import Theorems.hex_76.hex_bb.Thm_OAI_Laughlin_Certificate_source_gram_16_7_15_s50
import Theorems.hex_a4.hex_34.Thm_OAI_Laughlin_Certificate_source_gram_16_7_1_s50
import Theorems.hex_26.hex_43.Thm_OAI_Laughlin_Certificate_source_gram_16_7_3_s50
import Theorems.hex_35.hex_30.Thm_OAI_Laughlin_Certificate_source_gram_16_7_5_s50
import Theorems.hex_68.hex_c3.Thm_OAI_Laughlin_Certificate_source_gram_16_7_7_s50
import Theorems.hex_2f.hex_70.Thm_OAI_Laughlin_Certificate_source_gram_16_7_9_s50
import Theorems.hex_1b.hex_fd.Thm_OAI_Laughlin_Certificate_source_gram_16_9_11_s50
import Theorems.hex_fa.hex_e5.Thm_OAI_Laughlin_Certificate_source_gram_16_9_13_s50
import Theorems.hex_f5.hex_38.Thm_OAI_Laughlin_Certificate_source_gram_16_9_15_s50
import Theorems.hex_55.hex_5e.Thm_OAI_Laughlin_Certificate_source_gram_16_9_1_s50
import Theorems.hex_22.hex_e8.Thm_OAI_Laughlin_Certificate_source_gram_16_9_3_s50
import Theorems.hex_25.hex_cb.Thm_OAI_Laughlin_Certificate_source_gram_16_9_5_s50
import Theorems.hex_c1.hex_b3.Thm_OAI_Laughlin_Certificate_source_gram_16_9_7_s50
import Theorems.hex_ef.hex_18.Thm_OAI_Laughlin_Certificate_source_gram_16_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeQuadruples16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeQuadruples_16 : GramCompute.quadruples 16 = [(0,1,2,14), (0,1,3,13), (0,1,4,12), (0,1,5,11), (0,1,6,10), (0,1,7,9), (0,2,3,12), (0,2,4,11), (0,2,5,10), (0,2,6,9), (0,2,7,8), (0,3,4,10), (0,3,5,9), (0,3,6,8), (0,4,5,8), (0,4,6,7), (1,2,3,11), (1,2,4,10), (1,2,5,9), (1,2,6,8), (1,3,4,9), (1,3,5,8), (1,3,6,7), (1,4,5,7), (2,3,4,8), (2,3,5,7), (2,4,5,6)] := by
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram01Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_16_1_1 : GramCompute.ZFast 16 1 1 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_3 : GramCompute.ZFast 16 1 3 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_5 : GramCompute.ZFast 16 1 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_7 : GramCompute.ZFast 16 1 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_9 : GramCompute.ZFast 16 1 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_11 : GramCompute.ZFast 16 1 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_13 : GramCompute.ZFast 16 1 13 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_1_15 : GramCompute.ZFast 16 1 15 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeGram03Batch16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeGram_16_3_3 : GramCompute.ZFast 16 3 3 = (37362124800 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_3_5 : GramCompute.ZFast 16 3 5 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_3_7 : GramCompute.ZFast 16 3 7 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_3_9 : GramCompute.ZFast 16 3 9 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_3_11 : GramCompute.ZFast 16 3 11 = (0 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
  decide +kernel

theorem computeGram_16_3_13 : GramCompute.ZFast 16 3 13 = (-7005398400 : ℚ) := by
  unfold GramCompute.ZFast
  rw [computeQuadruples_16]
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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_GramData16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate

theorem source_gram_16_1_1 : Z 16 1 1 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_1

theorem source_gram_16_1_3 : Z 16 1 3 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_3

theorem source_gram_16_1_5 : Z 16 1 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_5

theorem source_gram_16_1_7 : Z 16 1 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_7

theorem source_gram_16_1_9 : Z 16 1 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_9

theorem source_gram_16_1_11 : Z 16 1 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_11

theorem source_gram_16_1_13 : Z 16 1 13 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_13

theorem source_gram_16_1_15 : Z 16 1 15 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_1_15

theorem source_gram_16_3_3 : Z 16 3 3 = (37362124800 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_3_3

theorem source_gram_16_3_5 : Z 16 3 5 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_3_5

theorem source_gram_16_3_7 : Z 16 3 7 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_3_7

theorem source_gram_16_3_9 : Z 16 3 9 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_3_9

theorem source_gram_16_3_11 : Z 16 3 11 = (0 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_3_11

theorem source_gram_16_3_13 : Z 16 3 13 = (-7005398400 : ℚ) := by
  rw [Z_eq_gramCompute]
  exact computeGram_16_3_13

theorem gram_16_s50_oai : gramRational 16 = candidateZ_16 := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact source_gram_16_1_1
  · exact source_gram_16_1_3
  · exact source_gram_16_1_5
  · exact source_gram_16_1_7
  · exact source_gram_16_1_9
  · exact source_gram_16_1_11
  · exact source_gram_16_1_13
  · exact source_gram_16_1_15
  · exact source_gram_16_3_1_s50
  · exact source_gram_16_3_3
  · exact source_gram_16_3_5
  · exact source_gram_16_3_7
  · exact source_gram_16_3_9
  · exact source_gram_16_3_11
  · exact source_gram_16_3_13
  · exact source_gram_16_3_15_s50
  · exact source_gram_16_5_1_s50
  · exact source_gram_16_5_3_s50
  · exact source_gram_16_5_5_s50
  · exact source_gram_16_5_7_s50
  · exact source_gram_16_5_9_s50
  · exact source_gram_16_5_11_s50
  · exact source_gram_16_5_13_s50
  · exact source_gram_16_5_15_s50
  · exact source_gram_16_7_1_s50
  · exact source_gram_16_7_3_s50
  · exact source_gram_16_7_5_s50
  · exact source_gram_16_7_7_s50
  · exact source_gram_16_7_9_s50
  · exact source_gram_16_7_11_s50
  · exact source_gram_16_7_13_s50
  · exact source_gram_16_7_15_s50
  · exact source_gram_16_9_1_s50
  · exact source_gram_16_9_3_s50
  · exact source_gram_16_9_5_s50
  · exact source_gram_16_9_7_s50
  · exact source_gram_16_9_9_s50
  · exact source_gram_16_9_11_s50
  · exact source_gram_16_9_13_s50
  · exact source_gram_16_9_15_s50
  · exact source_gram_16_11_1_s50
  · exact source_gram_16_11_3_s50
  · exact source_gram_16_11_5_s50
  · exact source_gram_16_11_7_s50
  · exact source_gram_16_11_9_s50
  · exact source_gram_16_11_11_s50
  · exact source_gram_16_11_13_s50
  · exact source_gram_16_11_15_s50
  · exact source_gram_16_13_1_s50
  · exact source_gram_16_13_3_s50
  · exact source_gram_16_13_5_s50
  · exact source_gram_16_13_7_s50
  · exact source_gram_16_13_9_s50
  · exact source_gram_16_13_11_s50
  · exact source_gram_16_13_13_s50
  · exact source_gram_16_13_15_s50
  · exact source_gram_16_15_1_s50
  · exact source_gram_16_15_3_s50
  · exact source_gram_16_15_5_s50
  · exact source_gram_16_15_7_s50
  · exact source_gram_16_15_9_s50
  · exact source_gram_16_15_11_s50
  · exact source_gram_16_15_13_s50
  · exact source_gram_16_15_15_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.gram_16_s50_oai := @OAI.Laughlin.Certificate.gram_16_s50_oai
