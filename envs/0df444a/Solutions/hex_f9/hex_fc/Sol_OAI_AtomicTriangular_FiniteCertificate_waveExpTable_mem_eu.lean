-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.waveExpTable_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T13:06:41.517325+00:00
-- url     : https://prove2.me/submissions/e7090f6b-1b35-4e74-86f4-b5ea9d125dd4

import Mathlib
import Definitions.hex_29.hex_38.Def_OAIQ334E009
import Theorems.hex_bd.hex_fa.Thm_OAI_AtomicTriangular_FiniteCertificate_phaseHTable0_mem_eu
import Theorems.hex_90.hex_79.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_12_mem_eu
import Theorems.hex_69.hex_4b.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_13_mem_eu
import Theorems.hex_fc.hex_ac.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_19_mem_eu
import Theorems.hex_d2.hex_b3.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_1_mem_eu
import Theorems.hex_2f.hex_d3.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_21_mem_eu
import Theorems.hex_85.hex_a2.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_3_mem_eu
import Theorems.hex_e4.hex_b6.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_4_mem_eu
import Theorems.hex_69.hex_c1.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_7_mem_eu
import Theorems.hex_0c.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp0_9_mem_eu
import Theorems.hex_0c.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_12_mem_eu
import Theorems.hex_02.hex_54.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_13_mem_eu
import Theorems.hex_8b.hex_d2.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_16_mem_eu
import Theorems.hex_cc.hex_c3.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_19_mem_eu
import Theorems.hex_62.hex_43.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_1_mem_eu
import Theorems.hex_a8.hex_8e.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_21_mem_eu
import Theorems.hex_0e.hex_64.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_3_mem_eu
import Theorems.hex_60.hex_51.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_4_mem_eu
import Theorems.hex_41.hex_d4.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_7_mem_eu
import Theorems.hex_42.hex_a8.Thm_OAI_AtomicTriangular_FiniteCertificate_waveExp1_9_mem_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Certificate_WaveExpData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma waveExp0_16_calc (j : Fin 31) : ((phaseHTable0 j).mul (CI.point 16)).exp = waveExp0_16 j := by
  revert j
  decide +kernel
lemma waveExp0_16_mem (j : Fin 31) : (waveExp0_16 j).Mem
    (exp (I*Real.pi*zeta (damping 0) (damping 1) (frequency j)*((16:ℤ):ℂ))) := by
  rw [← waveExp0_16_calc]
  exact CI.mem_exp_checked (CI.mem_mul (phaseHTable0_mem_eu j) (CI.mem_point 16)) (by
    revert j
    decide +kernel)
lemma waveExpTable_mem_eu_oai (q : Fin 2) (n : Fin 10) (j : Fin 31) : (waveExpTable q n j).Mem
    (exp (I*Real.pi*zeta (damping q) (damping 1) (frequency j)*(finiteNode n:ℂ))) := by
  fin_cases q <;> fin_cases n
  · exact waveExp0_1_mem_eu j
  · exact waveExp0_3_mem_eu j
  · exact waveExp0_4_mem_eu j
  · exact waveExp0_7_mem_eu j
  · exact waveExp0_9_mem_eu j
  · exact waveExp0_12_mem_eu j
  · exact waveExp0_13_mem_eu j
  · exact waveExp0_16_mem j
  · exact waveExp0_19_mem_eu j
  · exact waveExp0_21_mem_eu j
  · exact waveExp1_1_mem_eu j
  · exact waveExp1_3_mem_eu j
  · exact waveExp1_4_mem_eu j
  · exact waveExp1_7_mem_eu j
  · exact waveExp1_9_mem_eu j
  · exact waveExp1_12_mem_eu j
  · exact waveExp1_13_mem_eu j
  · exact waveExp1_16_mem_eu j
  · exact waveExp1_19_mem_eu j
  · exact waveExp1_21_mem_eu j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.waveExpTable_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.waveExpTable_mem_eu_oai
