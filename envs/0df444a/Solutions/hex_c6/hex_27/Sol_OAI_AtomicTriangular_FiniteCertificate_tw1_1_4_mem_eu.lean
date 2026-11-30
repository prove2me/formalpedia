-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw1_1_4_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-13T19:23:27.910209+00:00
-- url     : https://prove2.me/submissions/4b4e158b-799f-4337-8618-05c34196dc78

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011
import Definitions.hex_96.hex_c2.Def_OAIQ334E025
import Theorems.hex_ee.hex_b5.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorWaveBox_mem_eu
import Theorems.hex_1a.hex_08.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_0_calc_eu
import Theorems.hex_45.hex_b7.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_10_calc_eu
import Theorems.hex_c0.hex_7a.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_11_calc_eu
import Theorems.hex_9e.hex_cf.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_12_calc_eu
import Theorems.hex_60.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_13_calc_eu
import Theorems.hex_f2.hex_29.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_14_calc_eu
import Theorems.hex_65.hex_a3.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_15_calc_eu
import Theorems.hex_dd.hex_60.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_1_calc_eu
import Theorems.hex_75.hex_a0.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_2_calc_eu
import Theorems.hex_fa.hex_66.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_3_calc_eu
import Theorems.hex_db.hex_de.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_4_calc_eu
import Theorems.hex_00.hex_18.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_5_calc_eu
import Theorems.hex_eb.hex_61.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_6_calc_eu
import Theorems.hex_69.hex_97.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_7_calc_eu
import Theorems.hex_da.hex_72.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_8_calc_eu
import Theorems.hex_6f.hex_2c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw1_1_4_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorWave114
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw1_1_4_16_calc (j : Fin 31) : taylorWaveBox 1 1 4 16 j = tw1_1_4_16 j := by
  revert j
  decide +kernel
lemma tw1_1_4_17_calc (j : Fin 31) : taylorWaveBox 1 1 4 17 j = tw1_1_4_17 j := by
  revert j
  decide +kernel
lemma tw1_1_4_18_calc (j : Fin 31) : taylorWaveBox 1 1 4 18 j = tw1_1_4_18 j := by
  revert j
  decide +kernel
lemma tw1_1_4_19_calc (j : Fin 31) : taylorWaveBox 1 1 4 19 j = tw1_1_4_19 j := by
  revert j
  decide +kernel
lemma tw1_1_4_20_calc (j : Fin 31) : taylorWaveBox 1 1 4 20 j = tw1_1_4_20 j := by
  revert j
  decide +kernel
lemma tw1_1_4_mem_eu_oai (l : Fin 21) (j : Fin 31) : (tw1_1_4 l j).Mem (taylorWave 1 1 (nearNode 4) l.val (frequency j)) := by
  have he : taylorWaveBox 1 1 4 l j = tw1_1_4 l j := by
    fin_cases l
    · exact tw1_1_4_0_calc_eu j
    · exact tw1_1_4_1_calc_eu j
    · exact tw1_1_4_2_calc_eu j
    · exact tw1_1_4_3_calc_eu j
    · exact tw1_1_4_4_calc_eu j
    · exact tw1_1_4_5_calc_eu j
    · exact tw1_1_4_6_calc_eu j
    · exact tw1_1_4_7_calc_eu j
    · exact tw1_1_4_8_calc_eu j
    · exact tw1_1_4_9_calc_eu j
    · exact tw1_1_4_10_calc_eu j
    · exact tw1_1_4_11_calc_eu j
    · exact tw1_1_4_12_calc_eu j
    · exact tw1_1_4_13_calc_eu j
    · exact tw1_1_4_14_calc_eu j
    · exact tw1_1_4_15_calc_eu j
    · exact tw1_1_4_16_calc j
    · exact tw1_1_4_17_calc j
    · exact tw1_1_4_18_calc j
    · exact tw1_1_4_19_calc j
    · exact tw1_1_4_20_calc j
  rw [← he]
  exact taylorWaveBox_mem_eu 1 1 4 l j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw1_1_4_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tw1_1_4_mem_eu_oai
