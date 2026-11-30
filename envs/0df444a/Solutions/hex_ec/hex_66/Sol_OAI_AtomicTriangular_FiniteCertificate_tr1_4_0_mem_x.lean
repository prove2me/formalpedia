-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr1_4_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:56:32.867336+00:00
-- url     : https://prove2.me/submissions/4d32d6cf-2d2b-4930-b310-7ae470062a34

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_ac.hex_ec.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_0_calc_x
import Theorems.hex_85.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_10_calc_x
import Theorems.hex_3c.hex_7d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_11_calc_x
import Theorems.hex_85.hex_eb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_12_calc_x
import Theorems.hex_7a.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_13_calc_x
import Theorems.hex_04.hex_82.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_14_calc_x
import Theorems.hex_d9.hex_c1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_15_calc_x
import Theorems.hex_4b.hex_15.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_16_calc_x
import Theorems.hex_d1.hex_ed.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_17_calc_x
import Theorems.hex_77.hex_69.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_19_calc_x
import Theorems.hex_8f.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_1_calc_x
import Theorems.hex_40.hex_16.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_2_calc_x
import Theorems.hex_52.hex_4a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_3_calc_x
import Theorems.hex_9f.hex_05.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_4_calc_x
import Theorems.hex_8e.hex_52.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_5_calc_x
import Theorems.hex_00.hex_5f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_6_calc_x
import Theorems.hex_fd.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_7_calc_x
import Theorems.hex_ab.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_8_calc_x
import Theorems.hex_00.hex_bd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr1_4_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows14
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
lemma tr1_4_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr1_4_0 l r).Mem (taylorRow 1 (nearNode 4) (nearDisplacement 4 0) l.val r) := by
  have he : taylorRowBox 1 4 0 l r = tr1_4_0 l r := by
    fin_cases l
    · exact tr1_4_0_0_calc_x r
    · exact tr1_4_0_1_calc_x r
    · exact tr1_4_0_2_calc_x r
    · exact tr1_4_0_3_calc_x r
    · exact tr1_4_0_4_calc_x r
    · exact tr1_4_0_5_calc_x r
    · exact tr1_4_0_6_calc_x r
    · exact tr1_4_0_7_calc_x r
    · exact tr1_4_0_8_calc_x r
    · exact tr1_4_0_9_calc_x r
    · exact tr1_4_0_10_calc_x r
    · exact tr1_4_0_11_calc_x r
    · exact tr1_4_0_12_calc_x r
    · exact tr1_4_0_13_calc_x r
    · exact tr1_4_0_14_calc_x r
    · exact tr1_4_0_15_calc_x r
    · exact tr1_4_0_16_calc_x r
    · exact tr1_4_0_17_calc_x r
    · exact tr1_4_0_18_calc r
    · exact tr1_4_0_19_calc_x r
    · exact tr1_4_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 1 4 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr1_4_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr1_4_0_mem_x_oai
