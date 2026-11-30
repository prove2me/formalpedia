-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_4_0_mem_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T21:51:43.644522+00:00
-- url     : https://prove2.me/submissions/df039d3e-3e9f-4a65-857a-d9fdc9873bee

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023
import Theorems.hex_45.hex_ca.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_eu
import Theorems.hex_23.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_0_calc_eu
import Theorems.hex_44.hex_e6.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_10_calc_eu
import Theorems.hex_90.hex_c9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_11_calc_eu
import Theorems.hex_89.hex_81.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_12_calc_eu
import Theorems.hex_5f.hex_03.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_13_calc_eu
import Theorems.hex_79.hex_eb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_14_calc_eu
import Theorems.hex_eb.hex_13.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_15_calc_eu
import Theorems.hex_07.hex_16.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_16_calc_eu
import Theorems.hex_aa.hex_04.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_17_calc_eu
import Theorems.hex_5d.hex_fa.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_19_calc_eu
import Theorems.hex_29.hex_10.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_1_calc_eu
import Theorems.hex_5d.hex_48.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_2_calc_eu
import Theorems.hex_29.hex_12.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_3_calc_eu
import Theorems.hex_c4.hex_d9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_4_calc_eu
import Theorems.hex_40.hex_19.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_5_calc_eu
import Theorems.hex_4a.hex_d0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_6_calc_eu
import Theorems.hex_8e.hex_d2.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_7_calc_eu
import Theorems.hex_5c.hex_fe.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_8_calc_eu
import Theorems.hex_94.hex_08.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_9_calc_eu

section
-- module Solutions.OAIQ334_EU.Triangular_Taylor_TaylorRows14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr1_4_0_18_calc (r : Fin 8) : taylorRowBox 1 4 0 18 r = tr1_4_0_18 r := by
  revert r
  decide +kernel
lemma tr1_4_0_20_calc (r : Fin 8) : taylorRowBox 1 4 0 20 r = tr1_4_0_20 r := by
  revert r
  decide +kernel
lemma tr1_4_0_mem_eu_oai (l : Fin 21) (r : Fin 8) : (tr1_4_0 l r).Mem (taylorRow 1 (nearNode 4) (nearDisplacement 4 0) l.val r) := by
  have he : taylorRowBox 1 4 0 l r = tr1_4_0 l r := by
    fin_cases l
    · exact tr1_4_0_0_calc_eu r
    · exact tr1_4_0_1_calc_eu r
    · exact tr1_4_0_2_calc_eu r
    · exact tr1_4_0_3_calc_eu r
    · exact tr1_4_0_4_calc_eu r
    · exact tr1_4_0_5_calc_eu r
    · exact tr1_4_0_6_calc_eu r
    · exact tr1_4_0_7_calc_eu r
    · exact tr1_4_0_8_calc_eu r
    · exact tr1_4_0_9_calc_eu r
    · exact tr1_4_0_10_calc_eu r
    · exact tr1_4_0_11_calc_eu r
    · exact tr1_4_0_12_calc_eu r
    · exact tr1_4_0_13_calc_eu r
    · exact tr1_4_0_14_calc_eu r
    · exact tr1_4_0_15_calc_eu r
    · exact tr1_4_0_16_calc_eu r
    · exact tr1_4_0_17_calc_eu r
    · exact tr1_4_0_18_calc r
    · exact tr1_4_0_19_calc_eu r
    · exact tr1_4_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_eu 1 4 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_4_0_mem_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_4_0_mem_eu_oai
