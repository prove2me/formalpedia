-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_6_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T19:26:23.317802+00:00
-- url     : https://prove2.me/submissions/08340c40-8a89-4f51-a72e-e5bba226e65c

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_6d.hex_5f.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_10_calc_eu
import Theorems.hex_b4.hex_79.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_11_calc_eu
import Theorems.hex_08.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_12_calc_eu
import Theorems.hex_fa.hex_d8.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_13_calc_eu
import Theorems.hex_e8.hex_99.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_14_calc_eu
import Theorems.hex_b2.hex_52.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_15_calc_eu
import Theorems.hex_be.hex_1c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_16_calc_eu
import Theorems.hex_4b.hex_66.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_1_calc_eu
import Theorems.hex_c6.hex_f4.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_2_calc_eu
import Theorems.hex_4c.hex_9a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_3_calc_eu
import Theorems.hex_18.hex_f7.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_4_calc_eu
import Theorems.hex_59.hex_14.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_5_calc_eu
import Theorems.hex_ab.hex_15.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_6_calc_eu
import Theorems.hex_9b.hex_fc.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_7_calc_eu
import Theorems.hex_db.hex_22.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_8_calc_eu
import Theorems.hex_39.hex_98.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_6_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave116
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_6_0_calc (j : Fin 31) : taylorWaveBox 1 1 6 0 j = tw1_1_6_0 j := by
  revert j
  decide +kernel
lemma tw1_1_6_17_calc (j : Fin 31) : taylorWaveBox 1 1 6 17 j = tw1_1_6_17 j := by
  revert j
  decide +kernel
lemma tw1_1_6_18_calc (j : Fin 31) : taylorWaveBox 1 1 6 18 j = tw1_1_6_18 j := by
  revert j
  decide +kernel
lemma tw1_1_6_19_calc (j : Fin 31) : taylorWaveBox 1 1 6 19 j = tw1_1_6_19 j := by
  revert j
  decide +kernel
lemma tw1_1_6_20_calc (j : Fin 31) : taylorWaveBox 1 1 6 20 j = tw1_1_6_20 j := by
  revert j
  decide +kernel
lemma tw1_1_6_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw1_1_6 l j).Mem (taylorWave 1 1 (nearNode 6) l.val (frequency j)) := by
  have he : taylorWaveBox 1 1 6 l j = tw1_1_6 l j := by
    fin_cases l
    · exact tw1_1_6_0_calc j
    · exact tw1_1_6_1_calc_eu j
    · exact tw1_1_6_2_calc_eu j
    · exact tw1_1_6_3_calc_eu j
    · exact tw1_1_6_4_calc_eu j
    · exact tw1_1_6_5_calc_eu j
    · exact tw1_1_6_6_calc_eu j
    · exact tw1_1_6_7_calc_eu j
    · exact tw1_1_6_8_calc_eu j
    · exact tw1_1_6_9_calc_eu j
    · exact tw1_1_6_10_calc_eu j
    · exact tw1_1_6_11_calc_eu j
    · exact tw1_1_6_12_calc_eu j
    · exact tw1_1_6_13_calc_eu j
    · exact tw1_1_6_14_calc_eu j
    · exact tw1_1_6_15_calc_eu j
    · exact tw1_1_6_16_calc_eu j
    · exact tw1_1_6_17_calc j
    · exact tw1_1_6_18_calc j
    · exact tw1_1_6_19_calc j
    · exact tw1_1_6_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 1 1 6 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_6_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_6_mem_eu_oai
