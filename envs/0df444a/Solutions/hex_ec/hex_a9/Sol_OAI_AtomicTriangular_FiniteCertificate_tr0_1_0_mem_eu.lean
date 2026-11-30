-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:05:41.053142+00:00
-- url     : https://prove2.me/submissions/59a842d0-7fab-4cf9-b43e-2c1ebbad57bd

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_e4.hex_1e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_0_calc_eu
import Theorems.hex_16.hex_82.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_10_calc_eu
import Theorems.hex_71.hex_c7.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_11_calc_eu
import Theorems.hex_bf.hex_f2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_12_calc_eu
import Theorems.hex_ab.hex_16.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_13_calc_eu
import Theorems.hex_19.hex_3b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_14_calc_eu
import Theorems.hex_bc.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_15_calc_eu
import Theorems.hex_cc.hex_b1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_16_calc_eu
import Theorems.hex_85.hex_27.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_17_calc_eu
import Theorems.hex_bf.hex_81.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_18_calc_eu
import Theorems.hex_5c.hex_56.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_1_calc_eu
import Theorems.hex_f9.hex_07.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_2_calc_eu
import Theorems.hex_42.hex_c9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_3_calc_eu
import Theorems.hex_96.hex_02.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_4_calc_eu
import Theorems.hex_7a.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_5_calc_eu
import Theorems.hex_9e.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_6_calc_eu
import Theorems.hex_4e.hex_2a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_7_calc_eu
import Theorems.hex_0f.hex_2d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_8_calc_eu
import Theorems.hex_e9.hex_a9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_1_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows01
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_1_0_19_calc (r : Fin 8) : taylorRowBox 0 1 0 19 r = tr0_1_0_19 r := by
  revert r
  decide +kernel
lemma tr0_1_0_20_calc (r : Fin 8) : taylorRowBox 0 1 0 20 r = tr0_1_0_20 r := by
  revert r
  decide +kernel
lemma tr0_1_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr0_1_0 l r).Mem (taylorRow 0 (nearNode 1) (nearDisplacement 1 0) l.val r) := by
  have he : taylorRowBox 0 1 0 l r = tr0_1_0 l r := by
    fin_cases l
    · exact tr0_1_0_0_calc_eu r
    · exact tr0_1_0_1_calc_eu r
    · exact tr0_1_0_2_calc_eu r
    · exact tr0_1_0_3_calc_eu r
    · exact tr0_1_0_4_calc_eu r
    · exact tr0_1_0_5_calc_eu r
    · exact tr0_1_0_6_calc_eu r
    · exact tr0_1_0_7_calc_eu r
    · exact tr0_1_0_8_calc_eu r
    · exact tr0_1_0_9_calc_eu r
    · exact tr0_1_0_10_calc_eu r
    · exact tr0_1_0_11_calc_eu r
    · exact tr0_1_0_12_calc_eu r
    · exact tr0_1_0_13_calc_eu r
    · exact tr0_1_0_14_calc_eu r
    · exact tr0_1_0_15_calc_eu r
    · exact tr0_1_0_16_calc_eu r
    · exact tr0_1_0_17_calc_eu r
    · exact tr0_1_0_18_calc_eu r
    · exact tr0_1_0_19_calc r
    · exact tr0_1_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 0 1 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_mem_eu_oai
