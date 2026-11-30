-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_18_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:35:39.353921+00:00
-- url     : https://prove2.me/submissions/42c3b82d-0723-4e71-942d-a0233d53eb2b

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_ba.hex_e5.Def_OAIQ050L002
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_1d.hex_d5.Thm_OAI_Laughlin_Certificate_computeLDL_18_1_8_s50
import Theorems.hex_61.hex_87.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_0_s50
import Theorems.hex_6a.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_1_s50
import Theorems.hex_fd.hex_25.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_2_s50
import Theorems.hex_44.hex_c5.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_3_s50
import Theorems.hex_ee.hex_5c.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_4_s50
import Theorems.hex_ff.hex_bc.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_5_s50
import Theorems.hex_23.hex_b2.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_6_s50
import Theorems.hex_fd.hex_c6.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_7_s50
import Theorems.hex_00.hex_7f.Thm_OAI_Laughlin_Certificate_computeLDL_18_2_8_s50
import Theorems.hex_5d.hex_5b.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_0_s50
import Theorems.hex_a4.hex_9f.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_1_s50
import Theorems.hex_78.hex_29.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_2_s50
import Theorems.hex_8f.hex_83.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_3_s50
import Theorems.hex_f1.hex_a0.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_4_s50
import Theorems.hex_39.hex_9e.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_5_s50
import Theorems.hex_f8.hex_41.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_6_s50
import Theorems.hex_fb.hex_aa.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_7_s50
import Theorems.hex_72.hex_b3.Thm_OAI_Laughlin_Certificate_computeLDL_18_3_8_s50
import Theorems.hex_ab.hex_34.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_0_s50
import Theorems.hex_37.hex_0c.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_1_s50
import Theorems.hex_5e.hex_fb.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_2_s50
import Theorems.hex_88.hex_f2.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_3_s50
import Theorems.hex_11.hex_c0.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_4_s50
import Theorems.hex_54.hex_ed.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_5_s50
import Theorems.hex_7b.hex_f0.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_6_s50
import Theorems.hex_ef.hex_a9.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_7_s50
import Theorems.hex_ca.hex_f3.Thm_OAI_Laughlin_Certificate_computeLDL_18_4_8_s50
import Theorems.hex_18.hex_cb.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_0_s50
import Theorems.hex_b9.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_1_s50
import Theorems.hex_39.hex_fe.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_2_s50
import Theorems.hex_bb.hex_27.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_3_s50
import Theorems.hex_83.hex_69.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_4_s50
import Theorems.hex_77.hex_22.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_5_s50
import Theorems.hex_66.hex_e1.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_6_s50
import Theorems.hex_69.hex_4d.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_7_s50
import Theorems.hex_ed.hex_68.Thm_OAI_Laughlin_Certificate_computeLDL_18_5_8_s50
import Theorems.hex_06.hex_7d.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_0_s50
import Theorems.hex_5d.hex_6f.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_1_s50
import Theorems.hex_cf.hex_ea.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_2_s50
import Theorems.hex_39.hex_79.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_3_s50
import Theorems.hex_f6.hex_d6.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_4_s50
import Theorems.hex_41.hex_63.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_5_s50
import Theorems.hex_7b.hex_bc.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_6_s50
import Theorems.hex_57.hex_32.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_7_s50
import Theorems.hex_f3.hex_77.Thm_OAI_Laughlin_Certificate_computeLDL_18_6_8_s50
import Theorems.hex_b2.hex_48.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_0_s50
import Theorems.hex_68.hex_1b.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_1_s50
import Theorems.hex_a1.hex_ae.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_2_s50
import Theorems.hex_71.hex_82.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_3_s50
import Theorems.hex_73.hex_94.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_4_s50
import Theorems.hex_26.hex_ee.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_5_s50
import Theorems.hex_77.hex_fe.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_6_s50
import Theorems.hex_64.hex_53.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_7_s50
import Theorems.hex_9c.hex_c0.Thm_OAI_Laughlin_Certificate_computeLDL_18_7_8_s50
import Theorems.hex_18.hex_37.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_0_s50
import Theorems.hex_d5.hex_e4.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_1_s50
import Theorems.hex_b6.hex_14.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_2_s50
import Theorems.hex_c9.hex_57.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_3_s50
import Theorems.hex_46.hex_5e.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_4_s50
import Theorems.hex_98.hex_2b.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_5_s50
import Theorems.hex_57.hex_89.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_6_s50
import Theorems.hex_35.hex_bc.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_7_s50
import Theorems.hex_fe.hex_65.Thm_OAI_Laughlin_Certificate_computeLDL_18_8_8_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_18_0_0 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 0 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_1 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 1 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_2 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 2 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_3 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 3 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_4 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 4 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_5 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 5 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_6 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 6 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_7 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 7 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_0_8 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 0 8 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_18_1_0 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 0 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_1 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 1 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_2 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 2 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_3 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 3 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_4 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 4 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_5 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 5 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_6 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 6 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_18_1_7 : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 1 7 =
    (lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData18
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_18_s50_oai : MatrixCompute.compressed 18 candidateY_18 candidateZ_18 =
    lower_18 * Matrix.diagonal pivots_18 * lower_18.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_18_0_0
  · exact computeLDL_18_0_1
  · exact computeLDL_18_0_2
  · exact computeLDL_18_0_3
  · exact computeLDL_18_0_4
  · exact computeLDL_18_0_5
  · exact computeLDL_18_0_6
  · exact computeLDL_18_0_7
  · exact computeLDL_18_0_8
  · exact computeLDL_18_1_0
  · exact computeLDL_18_1_1
  · exact computeLDL_18_1_2
  · exact computeLDL_18_1_3
  · exact computeLDL_18_1_4
  · exact computeLDL_18_1_5
  · exact computeLDL_18_1_6
  · exact computeLDL_18_1_7
  · exact computeLDL_18_1_8_s50
  · exact computeLDL_18_2_0_s50
  · exact computeLDL_18_2_1_s50
  · exact computeLDL_18_2_2_s50
  · exact computeLDL_18_2_3_s50
  · exact computeLDL_18_2_4_s50
  · exact computeLDL_18_2_5_s50
  · exact computeLDL_18_2_6_s50
  · exact computeLDL_18_2_7_s50
  · exact computeLDL_18_2_8_s50
  · exact computeLDL_18_3_0_s50
  · exact computeLDL_18_3_1_s50
  · exact computeLDL_18_3_2_s50
  · exact computeLDL_18_3_3_s50
  · exact computeLDL_18_3_4_s50
  · exact computeLDL_18_3_5_s50
  · exact computeLDL_18_3_6_s50
  · exact computeLDL_18_3_7_s50
  · exact computeLDL_18_3_8_s50
  · exact computeLDL_18_4_0_s50
  · exact computeLDL_18_4_1_s50
  · exact computeLDL_18_4_2_s50
  · exact computeLDL_18_4_3_s50
  · exact computeLDL_18_4_4_s50
  · exact computeLDL_18_4_5_s50
  · exact computeLDL_18_4_6_s50
  · exact computeLDL_18_4_7_s50
  · exact computeLDL_18_4_8_s50
  · exact computeLDL_18_5_0_s50
  · exact computeLDL_18_5_1_s50
  · exact computeLDL_18_5_2_s50
  · exact computeLDL_18_5_3_s50
  · exact computeLDL_18_5_4_s50
  · exact computeLDL_18_5_5_s50
  · exact computeLDL_18_5_6_s50
  · exact computeLDL_18_5_7_s50
  · exact computeLDL_18_5_8_s50
  · exact computeLDL_18_6_0_s50
  · exact computeLDL_18_6_1_s50
  · exact computeLDL_18_6_2_s50
  · exact computeLDL_18_6_3_s50
  · exact computeLDL_18_6_4_s50
  · exact computeLDL_18_6_5_s50
  · exact computeLDL_18_6_6_s50
  · exact computeLDL_18_6_7_s50
  · exact computeLDL_18_6_8_s50
  · exact computeLDL_18_7_0_s50
  · exact computeLDL_18_7_1_s50
  · exact computeLDL_18_7_2_s50
  · exact computeLDL_18_7_3_s50
  · exact computeLDL_18_7_4_s50
  · exact computeLDL_18_7_5_s50
  · exact computeLDL_18_7_6_s50
  · exact computeLDL_18_7_7_s50
  · exact computeLDL_18_7_8_s50
  · exact computeLDL_18_8_0_s50
  · exact computeLDL_18_8_1_s50
  · exact computeLDL_18_8_2_s50
  · exact computeLDL_18_8_3_s50
  · exact computeLDL_18_8_4_s50
  · exact computeLDL_18_8_5_s50
  · exact computeLDL_18_8_6_s50
  · exact computeLDL_18_8_7_s50
  · exact computeLDL_18_8_8_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_18_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_18_s50_oai
