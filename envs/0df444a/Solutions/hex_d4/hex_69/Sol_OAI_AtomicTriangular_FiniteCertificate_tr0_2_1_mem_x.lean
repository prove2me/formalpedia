-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_2_1_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:03:32.929333+00:00
-- url     : https://prove2.me/submissions/66dd108c-630b-4bdc-998f-93991f143228

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_63.hex_99.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_0_calc_x
import Theorems.hex_4b.hex_6d.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_10_calc_x
import Theorems.hex_bb.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_11_calc_x
import Theorems.hex_6a.hex_11.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_12_calc_x
import Theorems.hex_7a.hex_98.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_13_calc_x
import Theorems.hex_68.hex_e3.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_14_calc_x
import Theorems.hex_84.hex_e1.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_15_calc_x
import Theorems.hex_5b.hex_7c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_16_calc_x
import Theorems.hex_f8.hex_cd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_17_calc_x
import Theorems.hex_77.hex_f0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_18_calc_x
import Theorems.hex_4a.hex_56.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_1_calc_x
import Theorems.hex_d2.hex_45.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_2_calc_x
import Theorems.hex_71.hex_af.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_3_calc_x
import Theorems.hex_43.hex_74.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_4_calc_x
import Theorems.hex_bf.hex_75.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_5_calc_x
import Theorems.hex_20.hex_f0.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_6_calc_x
import Theorems.hex_fe.hex_24.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_7_calc_x
import Theorems.hex_d2.hex_9e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_8_calc_x
import Theorems.hex_14.hex_f8.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_2_1_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows02
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_2_1_19_calc (r : Fin 8) : taylorRowBox 0 2 1 19 r = tr0_2_1_19 r := by
  revert r
  decide +kernel
lemma tr0_2_1_20_calc (r : Fin 8) : taylorRowBox 0 2 1 20 r = tr0_2_1_20 r := by
  revert r
  decide +kernel
lemma tr0_2_1_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_2_1 l r).Mem (taylorRow 0 (nearNode 2) (nearDisplacement 2 1) l.val r) := by
  have he : taylorRowBox 0 2 1 l r = tr0_2_1 l r := by
    fin_cases l
    · exact tr0_2_1_0_calc_x r
    · exact tr0_2_1_1_calc_x r
    · exact tr0_2_1_2_calc_x r
    · exact tr0_2_1_3_calc_x r
    · exact tr0_2_1_4_calc_x r
    · exact tr0_2_1_5_calc_x r
    · exact tr0_2_1_6_calc_x r
    · exact tr0_2_1_7_calc_x r
    · exact tr0_2_1_8_calc_x r
    · exact tr0_2_1_9_calc_x r
    · exact tr0_2_1_10_calc_x r
    · exact tr0_2_1_11_calc_x r
    · exact tr0_2_1_12_calc_x r
    · exact tr0_2_1_13_calc_x r
    · exact tr0_2_1_14_calc_x r
    · exact tr0_2_1_15_calc_x r
    · exact tr0_2_1_16_calc_x r
    · exact tr0_2_1_17_calc_x r
    · exact tr0_2_1_18_calc_x r
    · exact tr0_2_1_19_calc r
    · exact tr0_2_1_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 2 1 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_2_1_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_2_1_mem_x_oai
