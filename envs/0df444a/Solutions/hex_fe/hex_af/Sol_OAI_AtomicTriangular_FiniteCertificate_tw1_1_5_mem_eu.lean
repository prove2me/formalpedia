-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_5_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T19:24:57.268857+00:00
-- url     : https://prove2.me/submissions/d6889f22-b61b-45a7-80b4-54673d28bd00

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_46.hex_34.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_0_calc_eu
import Theorems.hex_04.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_10_calc_eu
import Theorems.hex_d4.hex_f7.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_11_calc_eu
import Theorems.hex_c3.hex_76.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_12_calc_eu
import Theorems.hex_76.hex_8b.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_13_calc_eu
import Theorems.hex_d0.hex_83.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_14_calc_eu
import Theorems.hex_bf.hex_4e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_15_calc_eu
import Theorems.hex_5b.hex_d1.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_1_calc_eu
import Theorems.hex_3e.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_2_calc_eu
import Theorems.hex_34.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_3_calc_eu
import Theorems.hex_7e.hex_c2.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_4_calc_eu
import Theorems.hex_4d.hex_f3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_5_calc_eu
import Theorems.hex_8f.hex_42.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_6_calc_eu
import Theorems.hex_bd.hex_a4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_7_calc_eu
import Theorems.hex_69.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_8_calc_eu
import Theorems.hex_c4.hex_fa.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_5_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave115
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_5_16_calc (j : Fin 31) : taylorWaveBox 1 1 5 16 j = tw1_1_5_16 j := by
  revert j
  decide +kernel
lemma tw1_1_5_17_calc (j : Fin 31) : taylorWaveBox 1 1 5 17 j = tw1_1_5_17 j := by
  revert j
  decide +kernel
lemma tw1_1_5_18_calc (j : Fin 31) : taylorWaveBox 1 1 5 18 j = tw1_1_5_18 j := by
  revert j
  decide +kernel
lemma tw1_1_5_19_calc (j : Fin 31) : taylorWaveBox 1 1 5 19 j = tw1_1_5_19 j := by
  revert j
  decide +kernel
lemma tw1_1_5_20_calc (j : Fin 31) : taylorWaveBox 1 1 5 20 j = tw1_1_5_20 j := by
  revert j
  decide +kernel
lemma tw1_1_5_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw1_1_5 l j).Mem (taylorWave 1 1 (nearNode 5) l.val (frequency j)) := by
  have he : taylorWaveBox 1 1 5 l j = tw1_1_5 l j := by
    fin_cases l
    · exact tw1_1_5_0_calc_eu j
    · exact tw1_1_5_1_calc_eu j
    · exact tw1_1_5_2_calc_eu j
    · exact tw1_1_5_3_calc_eu j
    · exact tw1_1_5_4_calc_eu j
    · exact tw1_1_5_5_calc_eu j
    · exact tw1_1_5_6_calc_eu j
    · exact tw1_1_5_7_calc_eu j
    · exact tw1_1_5_8_calc_eu j
    · exact tw1_1_5_9_calc_eu j
    · exact tw1_1_5_10_calc_eu j
    · exact tw1_1_5_11_calc_eu j
    · exact tw1_1_5_12_calc_eu j
    · exact tw1_1_5_13_calc_eu j
    · exact tw1_1_5_14_calc_eu j
    · exact tw1_1_5_15_calc_eu j
    · exact tw1_1_5_16_calc j
    · exact tw1_1_5_17_calc j
    · exact tw1_1_5_18_calc j
    · exact tw1_1_5_19_calc j
    · exact tw1_1_5_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 1 1 5 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_5_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_5_mem_eu_oai
