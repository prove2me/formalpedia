-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_19_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:36:32.051198+00:00
-- url     : https://prove2.me/submissions/8e394957-d3a6-45d0-8b31-1a6ecb18baac

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_ba.hex_e5.Def_OAIQ050L002
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_73.hex_a3.Thm_OAI_Laughlin_Certificate_computeLDL_19_1_9_s50
import Theorems.hex_c3.hex_ff.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_0_s50
import Theorems.hex_07.hex_7d.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_1_s50
import Theorems.hex_6d.hex_f0.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_2_s50
import Theorems.hex_e3.hex_88.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_3_s50
import Theorems.hex_e4.hex_9a.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_4_s50
import Theorems.hex_07.hex_ab.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_5_s50
import Theorems.hex_ef.hex_12.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_6_s50
import Theorems.hex_17.hex_0e.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_7_s50
import Theorems.hex_3f.hex_0e.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_8_s50
import Theorems.hex_b0.hex_7c.Thm_OAI_Laughlin_Certificate_computeLDL_19_2_9_s50
import Theorems.hex_17.hex_f1.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_0_s50
import Theorems.hex_92.hex_c1.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_1_s50
import Theorems.hex_0b.hex_50.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_2_s50
import Theorems.hex_fe.hex_3f.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_3_s50
import Theorems.hex_d6.hex_86.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_4_s50
import Theorems.hex_1a.hex_e8.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_5_s50
import Theorems.hex_e8.hex_0c.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_6_s50
import Theorems.hex_7c.hex_89.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_7_s50
import Theorems.hex_73.hex_41.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_8_s50
import Theorems.hex_dd.hex_e3.Thm_OAI_Laughlin_Certificate_computeLDL_19_3_9_s50
import Theorems.hex_29.hex_9a.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_0_s50
import Theorems.hex_a4.hex_91.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_1_s50
import Theorems.hex_c5.hex_f5.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_2_s50
import Theorems.hex_31.hex_f3.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_3_s50
import Theorems.hex_ba.hex_b5.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_4_s50
import Theorems.hex_39.hex_96.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_5_s50
import Theorems.hex_cd.hex_4f.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_6_s50
import Theorems.hex_7a.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_7_s50
import Theorems.hex_73.hex_9c.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_8_s50
import Theorems.hex_3b.hex_c9.Thm_OAI_Laughlin_Certificate_computeLDL_19_4_9_s50
import Theorems.hex_cc.hex_51.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_0_s50
import Theorems.hex_0b.hex_79.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_1_s50
import Theorems.hex_66.hex_54.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_2_s50
import Theorems.hex_22.hex_91.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_3_s50
import Theorems.hex_e2.hex_c6.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_4_s50
import Theorems.hex_b0.hex_d6.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_5_s50
import Theorems.hex_e9.hex_70.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_6_s50
import Theorems.hex_88.hex_ca.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_7_s50
import Theorems.hex_e6.hex_f6.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_8_s50
import Theorems.hex_8f.hex_7a.Thm_OAI_Laughlin_Certificate_computeLDL_19_5_9_s50
import Theorems.hex_ed.hex_37.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_0_s50
import Theorems.hex_37.hex_c2.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_1_s50
import Theorems.hex_db.hex_40.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_2_s50
import Theorems.hex_b4.hex_87.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_3_s50
import Theorems.hex_9f.hex_61.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_4_s50
import Theorems.hex_03.hex_31.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_5_s50
import Theorems.hex_b1.hex_74.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_6_s50
import Theorems.hex_90.hex_4c.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_7_s50
import Theorems.hex_58.hex_a2.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_8_s50
import Theorems.hex_26.hex_e1.Thm_OAI_Laughlin_Certificate_computeLDL_19_6_9_s50
import Theorems.hex_fe.hex_b7.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_0_s50
import Theorems.hex_aa.hex_8b.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_1_s50
import Theorems.hex_dd.hex_bf.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_2_s50
import Theorems.hex_c3.hex_85.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_3_s50
import Theorems.hex_52.hex_b2.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_4_s50
import Theorems.hex_34.hex_b2.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_5_s50
import Theorems.hex_96.hex_13.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_6_s50
import Theorems.hex_3a.hex_7c.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_7_s50
import Theorems.hex_e6.hex_e3.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_8_s50
import Theorems.hex_81.hex_a6.Thm_OAI_Laughlin_Certificate_computeLDL_19_7_9_s50
import Theorems.hex_a5.hex_63.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_0_s50
import Theorems.hex_b7.hex_54.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_1_s50
import Theorems.hex_7d.hex_bf.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_2_s50
import Theorems.hex_3f.hex_9c.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_3_s50
import Theorems.hex_d5.hex_b7.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_4_s50
import Theorems.hex_03.hex_26.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_5_s50
import Theorems.hex_10.hex_ac.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_6_s50
import Theorems.hex_fc.hex_da.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_7_s50
import Theorems.hex_6b.hex_95.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_8_s50
import Theorems.hex_01.hex_f8.Thm_OAI_Laughlin_Certificate_computeLDL_19_8_9_s50
import Theorems.hex_ed.hex_98.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_0_s50
import Theorems.hex_b7.hex_31.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_1_s50
import Theorems.hex_48.hex_19.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_2_s50
import Theorems.hex_d0.hex_e5.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_3_s50
import Theorems.hex_4e.hex_89.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_4_s50
import Theorems.hex_98.hex_13.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_5_s50
import Theorems.hex_47.hex_ee.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_6_s50
import Theorems.hex_be.hex_84.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_7_s50
import Theorems.hex_b9.hex_3c.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_8_s50
import Theorems.hex_31.hex_b8.Thm_OAI_Laughlin_Certificate_computeLDL_19_9_9_s50

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FourBody_MatrixCompute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate.MatrixCompute

open scoped BigOperators

theorem middle_apply (D : ℕ) (Y : Matrix (Fin ((D+1)/2)) (Fin ((D+1)/2)) ℚ)
    (i j : Fin ((D+1)/2)) :
    middle D Y i j =
      (if i = j then ((if copyLabel i = 1 then 2 else 0) + (3/10^6 : ℚ)) * copyWeight D i else 0) -
        copyWeight D i * Y i j * copyWeight D j := by
  simp only [middle, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply]

theorem compressed_apply (D : ℕ) (Y Z : Matrix (Fin ((D+1)/2)) (Fin ((D+1)/2)) ℚ)
    (i j : Fin ((D+1)/2)) :
    compressed D Y Z i j =
      ∑ k, (∑ l, Z i l *
        ((if l = k then ((if copyLabel l = 1 then 2 else 0) + (3/10^6 : ℚ)) * copyWeight D l else 0) -
          copyWeight D l * Y l k * copyWeight D k)) * Z k j := by
  simp only [compressed, Matrix.mul_apply, middle_apply]

theorem ldl_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (i j : Fin n) :
    (L * Matrix.diagonal d * L.transpose) i j = ∑ k, L i k * d k * L j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

end Laughlin.Certificate.MatrixCompute

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_19_0_0 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 0 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_1 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 1 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_2 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 2 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_3 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 3 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_4 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 4 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_5 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 5 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_6 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 6 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_7 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 7 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_8 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 8 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_0_9 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 0 9 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 0 9 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_19_1_0 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 0 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_1 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 1 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_2 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 2 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_3 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 3 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_4 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 4 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_5 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 5 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_6 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 6 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_7 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 7 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_19_1_8 : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 1 8 =
    (lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose) 1 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData19
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_19_s50_oai : MatrixCompute.compressed 19 candidateY_19 candidateZ_19 =
    lower_19 * Matrix.diagonal pivots_19 * lower_19.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_19_0_0
  · exact computeLDL_19_0_1
  · exact computeLDL_19_0_2
  · exact computeLDL_19_0_3
  · exact computeLDL_19_0_4
  · exact computeLDL_19_0_5
  · exact computeLDL_19_0_6
  · exact computeLDL_19_0_7
  · exact computeLDL_19_0_8
  · exact computeLDL_19_0_9
  · exact computeLDL_19_1_0
  · exact computeLDL_19_1_1
  · exact computeLDL_19_1_2
  · exact computeLDL_19_1_3
  · exact computeLDL_19_1_4
  · exact computeLDL_19_1_5
  · exact computeLDL_19_1_6
  · exact computeLDL_19_1_7
  · exact computeLDL_19_1_8
  · exact computeLDL_19_1_9_s50
  · exact computeLDL_19_2_0_s50
  · exact computeLDL_19_2_1_s50
  · exact computeLDL_19_2_2_s50
  · exact computeLDL_19_2_3_s50
  · exact computeLDL_19_2_4_s50
  · exact computeLDL_19_2_5_s50
  · exact computeLDL_19_2_6_s50
  · exact computeLDL_19_2_7_s50
  · exact computeLDL_19_2_8_s50
  · exact computeLDL_19_2_9_s50
  · exact computeLDL_19_3_0_s50
  · exact computeLDL_19_3_1_s50
  · exact computeLDL_19_3_2_s50
  · exact computeLDL_19_3_3_s50
  · exact computeLDL_19_3_4_s50
  · exact computeLDL_19_3_5_s50
  · exact computeLDL_19_3_6_s50
  · exact computeLDL_19_3_7_s50
  · exact computeLDL_19_3_8_s50
  · exact computeLDL_19_3_9_s50
  · exact computeLDL_19_4_0_s50
  · exact computeLDL_19_4_1_s50
  · exact computeLDL_19_4_2_s50
  · exact computeLDL_19_4_3_s50
  · exact computeLDL_19_4_4_s50
  · exact computeLDL_19_4_5_s50
  · exact computeLDL_19_4_6_s50
  · exact computeLDL_19_4_7_s50
  · exact computeLDL_19_4_8_s50
  · exact computeLDL_19_4_9_s50
  · exact computeLDL_19_5_0_s50
  · exact computeLDL_19_5_1_s50
  · exact computeLDL_19_5_2_s50
  · exact computeLDL_19_5_3_s50
  · exact computeLDL_19_5_4_s50
  · exact computeLDL_19_5_5_s50
  · exact computeLDL_19_5_6_s50
  · exact computeLDL_19_5_7_s50
  · exact computeLDL_19_5_8_s50
  · exact computeLDL_19_5_9_s50
  · exact computeLDL_19_6_0_s50
  · exact computeLDL_19_6_1_s50
  · exact computeLDL_19_6_2_s50
  · exact computeLDL_19_6_3_s50
  · exact computeLDL_19_6_4_s50
  · exact computeLDL_19_6_5_s50
  · exact computeLDL_19_6_6_s50
  · exact computeLDL_19_6_7_s50
  · exact computeLDL_19_6_8_s50
  · exact computeLDL_19_6_9_s50
  · exact computeLDL_19_7_0_s50
  · exact computeLDL_19_7_1_s50
  · exact computeLDL_19_7_2_s50
  · exact computeLDL_19_7_3_s50
  · exact computeLDL_19_7_4_s50
  · exact computeLDL_19_7_5_s50
  · exact computeLDL_19_7_6_s50
  · exact computeLDL_19_7_7_s50
  · exact computeLDL_19_7_8_s50
  · exact computeLDL_19_7_9_s50
  · exact computeLDL_19_8_0_s50
  · exact computeLDL_19_8_1_s50
  · exact computeLDL_19_8_2_s50
  · exact computeLDL_19_8_3_s50
  · exact computeLDL_19_8_4_s50
  · exact computeLDL_19_8_5_s50
  · exact computeLDL_19_8_6_s50
  · exact computeLDL_19_8_7_s50
  · exact computeLDL_19_8_8_s50
  · exact computeLDL_19_8_9_s50
  · exact computeLDL_19_9_0_s50
  · exact computeLDL_19_9_1_s50
  · exact computeLDL_19_9_2_s50
  · exact computeLDL_19_9_3_s50
  · exact computeLDL_19_9_4_s50
  · exact computeLDL_19_9_5_s50
  · exact computeLDL_19_9_6_s50
  · exact computeLDL_19_9_7_s50
  · exact computeLDL_19_9_8_s50
  · exact computeLDL_19_9_9_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_19_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_19_s50_oai
