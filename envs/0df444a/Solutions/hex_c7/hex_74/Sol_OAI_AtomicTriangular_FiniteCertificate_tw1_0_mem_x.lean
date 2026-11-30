-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:53:10.372181+00:00
-- url     : https://prove2.me/submissions/d07163c8-53a5-4c47-b729-6afa3ad9b412

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025
import Theorems.hex_4e.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_x
import Theorems.hex_42.hex_ef.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_0_mem_x
import Theorems.hex_4f.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_1_mem_x
import Theorems.hex_5a.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_2_mem_x
import Theorems.hex_8d.hex_49.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_3_mem_x
import Theorems.hex_04.hex_ea.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_4_mem_x
import Theorems.hex_72.hex_ee.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_5_mem_x
import Theorems.hex_86.hex_18.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_0_calc_x
import Theorems.hex_e7.hex_d0.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_10_calc_x
import Theorems.hex_46.hex_d6.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_11_calc_x
import Theorems.hex_95.hex_67.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_12_calc_x
import Theorems.hex_32.hex_8f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_13_calc_x
import Theorems.hex_02.hex_f1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_14_calc_x
import Theorems.hex_c3.hex_59.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_1_calc_x
import Theorems.hex_e7.hex_a1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_2_calc_x
import Theorems.hex_c3.hex_ab.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_3_calc_x
import Theorems.hex_d7.hex_8a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_4_calc_x
import Theorems.hex_82.hex_a9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_5_calc_x
import Theorems.hex_c5.hex_03.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_6_calc_x
import Theorems.hex_b2.hex_e4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_7_calc_x
import Theorems.hex_a7.hex_d5.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_8_calc_x
import Theorems.hex_7c.hex_03.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_0_6_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave106
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_6_15_calc (j : Fin 31) : taylorWaveBox 1 0 6 15 j = tw1_0_6_15 j := by
  revert j
  decide +kernel
lemma tw1_0_6_16_calc (j : Fin 31) : taylorWaveBox 1 0 6 16 j = tw1_0_6_16 j := by
  revert j
  decide +kernel
lemma tw1_0_6_17_calc (j : Fin 31) : taylorWaveBox 1 0 6 17 j = tw1_0_6_17 j := by
  revert j
  decide +kernel
lemma tw1_0_6_18_calc (j : Fin 31) : taylorWaveBox 1 0 6 18 j = tw1_0_6_18 j := by
  revert j
  decide +kernel
lemma tw1_0_6_19_calc (j : Fin 31) : taylorWaveBox 1 0 6 19 j = tw1_0_6_19 j := by
  revert j
  decide +kernel
lemma tw1_0_6_20_calc (j : Fin 31) : taylorWaveBox 1 0 6 20 j = tw1_0_6_20 j := by
  revert j
  decide +kernel
lemma tw1_0_6_mem (l : Fin 21) (j : Fin 31) : (tw1_0_6 l j).Mem (taylorWave 1 0 (nearNode 6) l.val (frequency j)) := by
  have he : taylorWaveBox 1 0 6 l j = tw1_0_6 l j := by
    fin_cases l
    · exact tw1_0_6_0_calc_x j
    · exact tw1_0_6_1_calc_x j
    · exact tw1_0_6_2_calc_x j
    · exact tw1_0_6_3_calc_x j
    · exact tw1_0_6_4_calc_x j
    · exact tw1_0_6_5_calc_x j
    · exact tw1_0_6_6_calc_x j
    · exact tw1_0_6_7_calc_x j
    · exact tw1_0_6_8_calc_x j
    · exact tw1_0_6_9_calc_x j
    · exact tw1_0_6_10_calc_x j
    · exact tw1_0_6_11_calc_x j
    · exact tw1_0_6_12_calc_x j
    · exact tw1_0_6_13_calc_x j
    · exact tw1_0_6_14_calc_x j
    · exact tw1_0_6_15_calc j
    · exact tw1_0_6_16_calc j
    · exact tw1_0_6_17_calc j
    · exact tw1_0_6_18_calc j
    · exact tw1_0_6_19_calc j
    · exact tw1_0_6_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_x 1 0 6 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_0_mem_x_oai (n : Fin 7) (l : Fin 21) (j : Fin 31) : (tw1_0 n l j).Mem (taylorWave 1 0 (nearNode n) l.val (frequency j)) := by
  fin_cases n
  · exact tw1_0_0_mem_x l j
  · exact tw1_0_1_mem_x l j
  · exact tw1_0_2_mem_x l j
  · exact tw1_0_3_mem_x l j
  · exact tw1_0_4_mem_x l j
  · exact tw1_0_5_mem_x l j
  · exact tw1_0_6_mem l j
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_0_mem_x_oai
