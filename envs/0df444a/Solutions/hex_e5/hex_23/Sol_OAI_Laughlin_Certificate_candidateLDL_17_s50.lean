-- Prove2me | solution 1 for OAI.Laughlin.Certificate.candidateLDL_17_s50
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-31T23:34:21.271946+00:00
-- url     : https://prove2.me/submissions/e21666ff-b07d-441d-a303-63949a1c48d1

import Mathlib
import Definitions.hex_53.hex_36.Def_OAIQ050L000
import Definitions.hex_ba.hex_e5.Def_OAIQ050L002
import Definitions.hex_51.hex_5f.Def_OAIQ050L003
import Definitions.hex_3e.hex_2c.Def_OAIQ050L004
import Definitions.hex_cd.hex_83.Def_OAIQ050L005
import Theorems.hex_93.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_17_1_8_s50
import Theorems.hex_cc.hex_6d.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_0_s50
import Theorems.hex_e4.hex_78.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_1_s50
import Theorems.hex_75.hex_8c.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_2_s50
import Theorems.hex_ca.hex_14.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_3_s50
import Theorems.hex_db.hex_40.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_4_s50
import Theorems.hex_b8.hex_7c.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_5_s50
import Theorems.hex_25.hex_92.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_6_s50
import Theorems.hex_21.hex_c8.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_7_s50
import Theorems.hex_e6.hex_79.Thm_OAI_Laughlin_Certificate_computeLDL_17_2_8_s50
import Theorems.hex_b0.hex_54.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_0_s50
import Theorems.hex_34.hex_36.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_1_s50
import Theorems.hex_3d.hex_23.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_2_s50
import Theorems.hex_22.hex_8f.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_3_s50
import Theorems.hex_0f.hex_ac.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_4_s50
import Theorems.hex_25.hex_1b.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_5_s50
import Theorems.hex_d4.hex_d2.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_6_s50
import Theorems.hex_8a.hex_f3.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_7_s50
import Theorems.hex_3c.hex_a7.Thm_OAI_Laughlin_Certificate_computeLDL_17_3_8_s50
import Theorems.hex_a7.hex_b0.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_0_s50
import Theorems.hex_06.hex_6e.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_1_s50
import Theorems.hex_d6.hex_80.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_2_s50
import Theorems.hex_de.hex_7b.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_3_s50
import Theorems.hex_5c.hex_2e.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_4_s50
import Theorems.hex_18.hex_eb.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_5_s50
import Theorems.hex_db.hex_20.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_6_s50
import Theorems.hex_25.hex_b1.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_7_s50
import Theorems.hex_e6.hex_0a.Thm_OAI_Laughlin_Certificate_computeLDL_17_4_8_s50
import Theorems.hex_ce.hex_cc.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_0_s50
import Theorems.hex_94.hex_5d.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_1_s50
import Theorems.hex_5c.hex_bb.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_2_s50
import Theorems.hex_bf.hex_c0.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_3_s50
import Theorems.hex_1e.hex_32.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_4_s50
import Theorems.hex_3e.hex_d2.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_5_s50
import Theorems.hex_86.hex_7c.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_6_s50
import Theorems.hex_cc.hex_4b.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_7_s50
import Theorems.hex_7b.hex_e0.Thm_OAI_Laughlin_Certificate_computeLDL_17_5_8_s50
import Theorems.hex_ed.hex_01.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_0_s50
import Theorems.hex_2f.hex_eb.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_1_s50
import Theorems.hex_a0.hex_73.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_2_s50
import Theorems.hex_e0.hex_17.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_3_s50
import Theorems.hex_d5.hex_1e.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_4_s50
import Theorems.hex_6e.hex_3e.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_5_s50
import Theorems.hex_bd.hex_04.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_6_s50
import Theorems.hex_fa.hex_8a.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_7_s50
import Theorems.hex_7e.hex_69.Thm_OAI_Laughlin_Certificate_computeLDL_17_6_8_s50
import Theorems.hex_e6.hex_5e.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_0_s50
import Theorems.hex_d8.hex_f2.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_1_s50
import Theorems.hex_4c.hex_9a.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_2_s50
import Theorems.hex_c0.hex_af.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_3_s50
import Theorems.hex_28.hex_3b.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_4_s50
import Theorems.hex_fe.hex_d2.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_5_s50
import Theorems.hex_a2.hex_82.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_6_s50
import Theorems.hex_36.hex_26.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_7_s50
import Theorems.hex_30.hex_0e.Thm_OAI_Laughlin_Certificate_computeLDL_17_7_8_s50
import Theorems.hex_30.hex_a3.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_0_s50
import Theorems.hex_42.hex_3b.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_1_s50
import Theorems.hex_44.hex_cf.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_2_s50
import Theorems.hex_1e.hex_a9.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_3_s50
import Theorems.hex_be.hex_05.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_4_s50
import Theorems.hex_8c.hex_39.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_5_s50
import Theorems.hex_92.hex_af.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_6_s50
import Theorems.hex_d4.hex_aa.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_7_s50
import Theorems.hex_3c.hex_3c.Thm_OAI_Laughlin_Certificate_computeLDL_17_8_8_s50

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
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL00Batch17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_17_0_0 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 0 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_1 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 1 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_2 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 2 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_3 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 3 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_4 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 4 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_5 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 5 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_6 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 6 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_7 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 7 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_0_8 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 0 8 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 0 8 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_ComputeLDL01Batch17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem computeLDL_17_1_0 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 0 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 0 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_1 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 1 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 1 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_2 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 2 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 2 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_3 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 3 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 3 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_4 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 4 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 4 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_5 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 5 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 5 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_6 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 6 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 6 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

theorem computeLDL_17_1_7 : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 1 7 =
    (lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose) 1 7 := by
  rw [MatrixCompute.compressed_apply, MatrixCompute.ldl_apply]
  decide +kernel

end Laughlin.Certificate

end OAI
end

section
-- module Solutions.OAIQ050_Laughlin.Laughlin_FiniteFlux_LDLData17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Laughlin.Certificate
theorem candidateLDL_17_s50_oai : MatrixCompute.compressed 17 candidateY_17 candidateZ_17 =
    lower_17 * Matrix.diagonal pivots_17 * lower_17.transpose := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact computeLDL_17_0_0
  · exact computeLDL_17_0_1
  · exact computeLDL_17_0_2
  · exact computeLDL_17_0_3
  · exact computeLDL_17_0_4
  · exact computeLDL_17_0_5
  · exact computeLDL_17_0_6
  · exact computeLDL_17_0_7
  · exact computeLDL_17_0_8
  · exact computeLDL_17_1_0
  · exact computeLDL_17_1_1
  · exact computeLDL_17_1_2
  · exact computeLDL_17_1_3
  · exact computeLDL_17_1_4
  · exact computeLDL_17_1_5
  · exact computeLDL_17_1_6
  · exact computeLDL_17_1_7
  · exact computeLDL_17_1_8_s50
  · exact computeLDL_17_2_0_s50
  · exact computeLDL_17_2_1_s50
  · exact computeLDL_17_2_2_s50
  · exact computeLDL_17_2_3_s50
  · exact computeLDL_17_2_4_s50
  · exact computeLDL_17_2_5_s50
  · exact computeLDL_17_2_6_s50
  · exact computeLDL_17_2_7_s50
  · exact computeLDL_17_2_8_s50
  · exact computeLDL_17_3_0_s50
  · exact computeLDL_17_3_1_s50
  · exact computeLDL_17_3_2_s50
  · exact computeLDL_17_3_3_s50
  · exact computeLDL_17_3_4_s50
  · exact computeLDL_17_3_5_s50
  · exact computeLDL_17_3_6_s50
  · exact computeLDL_17_3_7_s50
  · exact computeLDL_17_3_8_s50
  · exact computeLDL_17_4_0_s50
  · exact computeLDL_17_4_1_s50
  · exact computeLDL_17_4_2_s50
  · exact computeLDL_17_4_3_s50
  · exact computeLDL_17_4_4_s50
  · exact computeLDL_17_4_5_s50
  · exact computeLDL_17_4_6_s50
  · exact computeLDL_17_4_7_s50
  · exact computeLDL_17_4_8_s50
  · exact computeLDL_17_5_0_s50
  · exact computeLDL_17_5_1_s50
  · exact computeLDL_17_5_2_s50
  · exact computeLDL_17_5_3_s50
  · exact computeLDL_17_5_4_s50
  · exact computeLDL_17_5_5_s50
  · exact computeLDL_17_5_6_s50
  · exact computeLDL_17_5_7_s50
  · exact computeLDL_17_5_8_s50
  · exact computeLDL_17_6_0_s50
  · exact computeLDL_17_6_1_s50
  · exact computeLDL_17_6_2_s50
  · exact computeLDL_17_6_3_s50
  · exact computeLDL_17_6_4_s50
  · exact computeLDL_17_6_5_s50
  · exact computeLDL_17_6_6_s50
  · exact computeLDL_17_6_7_s50
  · exact computeLDL_17_6_8_s50
  · exact computeLDL_17_7_0_s50
  · exact computeLDL_17_7_1_s50
  · exact computeLDL_17_7_2_s50
  · exact computeLDL_17_7_3_s50
  · exact computeLDL_17_7_4_s50
  · exact computeLDL_17_7_5_s50
  · exact computeLDL_17_7_6_s50
  · exact computeLDL_17_7_7_s50
  · exact computeLDL_17_7_8_s50
  · exact computeLDL_17_8_0_s50
  · exact computeLDL_17_8_1_s50
  · exact computeLDL_17_8_2_s50
  · exact computeLDL_17_8_3_s50
  · exact computeLDL_17_8_4_s50
  · exact computeLDL_17_8_5_s50
  · exact computeLDL_17_8_6_s50
  · exact computeLDL_17_8_7_s50
  · exact computeLDL_17_8_8_s50

end Laughlin.Certificate

end OAI
end

theorem solution : type_of% @OAI.Laughlin.Certificate.candidateLDL_17_s50_oai := @OAI.Laughlin.Certificate.candidateLDL_17_s50_oai
