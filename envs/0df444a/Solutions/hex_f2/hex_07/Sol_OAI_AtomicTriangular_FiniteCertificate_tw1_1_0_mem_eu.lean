-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T22:15:59.705648+00:00
-- url     : https://prove2.me/submissions/f3c48db6-f3de-401a-a472-dd15ef151199

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_28.hex_a8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_0_calc_eu
import Theorems.hex_01.hex_f9.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_10_calc_eu
import Theorems.hex_80.hex_28.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_11_calc_eu
import Theorems.hex_24.hex_29.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_15_calc_eu
import Theorems.hex_9a.hex_89.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_16_calc_eu
import Theorems.hex_02.hex_86.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_17_calc_eu
import Theorems.hex_f1.hex_d0.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_18_calc_eu
import Theorems.hex_71.hex_44.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_1_calc_eu
import Theorems.hex_28.hex_b0.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_2_calc_eu
import Theorems.hex_ff.hex_40.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_3_calc_eu
import Theorems.hex_da.hex_47.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_4_calc_eu
import Theorems.hex_80.hex_59.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_5_calc_eu
import Theorems.hex_23.hex_f5.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_6_calc_eu
import Theorems.hex_fb.hex_50.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_7_calc_eu
import Theorems.hex_ac.hex_c3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_8_calc_eu
import Theorems.hex_ff.hex_8e.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave110
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_0_12_calc (j : Fin 31) : taylorWaveBox 1 1 0 12 j = tw1_1_0_12 j := by
  revert j
  decide +kernel
lemma tw1_1_0_13_calc (j : Fin 31) : taylorWaveBox 1 1 0 13 j = tw1_1_0_13 j := by
  revert j
  decide +kernel
lemma tw1_1_0_14_calc (j : Fin 31) : taylorWaveBox 1 1 0 14 j = tw1_1_0_14 j := by
  revert j
  decide +kernel
lemma tw1_1_0_19_calc (j : Fin 31) : taylorWaveBox 1 1 0 19 j = tw1_1_0_19 j := by
  revert j
  decide +kernel
lemma tw1_1_0_20_calc (j : Fin 31) : taylorWaveBox 1 1 0 20 j = tw1_1_0_20 j := by
  revert j
  decide +kernel
lemma tw1_1_0_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw1_1_0 l j).Mem (taylorWave 1 1 (nearNode 0) l.val (frequency j)) := by
  have he : taylorWaveBox 1 1 0 l j = tw1_1_0 l j := by
    fin_cases l
    · exact tw1_1_0_0_calc_eu j
    · exact tw1_1_0_1_calc_eu j
    · exact tw1_1_0_2_calc_eu j
    · exact tw1_1_0_3_calc_eu j
    · exact tw1_1_0_4_calc_eu j
    · exact tw1_1_0_5_calc_eu j
    · exact tw1_1_0_6_calc_eu j
    · exact tw1_1_0_7_calc_eu j
    · exact tw1_1_0_8_calc_eu j
    · exact tw1_1_0_9_calc_eu j
    · exact tw1_1_0_10_calc_eu j
    · exact tw1_1_0_11_calc_eu j
    · exact tw1_1_0_12_calc j
    · exact tw1_1_0_13_calc j
    · exact tw1_1_0_14_calc j
    · exact tw1_1_0_15_calc_eu j
    · exact tw1_1_0_16_calc_eu j
    · exact tw1_1_0_17_calc_eu j
    · exact tw1_1_0_18_calc_eu j
    · exact tw1_1_0_19_calc j
    · exact tw1_1_0_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 1 1 0 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_0_mem_eu_oai
