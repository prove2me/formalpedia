-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:51:12.376283+00:00
-- url     : https://prove2.me/submissions/65820fa6-7809-48b6-ad58-3616de06b35f

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023
import Theorems.hex_71.hex_bb.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorRowBox_mem_x
import Theorems.hex_bb.hex_02.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_0_calc_x
import Theorems.hex_de.hex_3e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_10_calc_x
import Theorems.hex_a5.hex_fc.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_11_calc_x
import Theorems.hex_a6.hex_45.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_12_calc_x
import Theorems.hex_83.hex_cb.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_13_calc_x
import Theorems.hex_c2.hex_6c.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_14_calc_x
import Theorems.hex_11.hex_e4.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_15_calc_x
import Theorems.hex_47.hex_6f.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_16_calc_x
import Theorems.hex_b7.hex_71.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_17_calc_x
import Theorems.hex_5b.hex_76.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_18_calc_x
import Theorems.hex_0b.hex_e9.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_1_calc_x
import Theorems.hex_51.hex_7b.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_2_calc_x
import Theorems.hex_3b.hex_4a.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_3_calc_x
import Theorems.hex_a1.hex_ae.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_4_calc_x
import Theorems.hex_b3.hex_88.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_5_calc_x
import Theorems.hex_91.hex_38.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_6_calc_x
import Theorems.hex_a3.hex_88.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_7_calc_x
import Theorems.hex_00.hex_dd.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_8_calc_x
import Theorems.hex_24.hex_5e.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_0_9_calc_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows00
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_0_0_19_calc (r : Fin 8) : taylorRowBox 0 0 0 19 r = tr0_0_0_19 r := by
  revert r
  decide +kernel
lemma tr0_0_0_20_calc (r : Fin 8) : taylorRowBox 0 0 0 20 r = tr0_0_0_20 r := by
  revert r
  decide +kernel
lemma tr0_0_0_mem_x_oai (l : Fin 21) (r : Fin 8) : (tr0_0_0 l r).Mem (taylorRow 0 (nearNode 0) (nearDisplacement 0 0) l.val r) := by
  have he : taylorRowBox 0 0 0 l r = tr0_0_0 l r := by
    fin_cases l
    · exact tr0_0_0_0_calc_x r
    · exact tr0_0_0_1_calc_x r
    · exact tr0_0_0_2_calc_x r
    · exact tr0_0_0_3_calc_x r
    · exact tr0_0_0_4_calc_x r
    · exact tr0_0_0_5_calc_x r
    · exact tr0_0_0_6_calc_x r
    · exact tr0_0_0_7_calc_x r
    · exact tr0_0_0_8_calc_x r
    · exact tr0_0_0_9_calc_x r
    · exact tr0_0_0_10_calc_x r
    · exact tr0_0_0_11_calc_x r
    · exact tr0_0_0_12_calc_x r
    · exact tr0_0_0_13_calc_x r
    · exact tr0_0_0_14_calc_x r
    · exact tr0_0_0_15_calc_x r
    · exact tr0_0_0_16_calc_x r
    · exact tr0_0_0_17_calc_x r
    · exact tr0_0_0_18_calc_x r
    · exact tr0_0_0_19_calc r
    · exact tr0_0_0_20_calc r
  rw [← he]
  exact taylorRowBox_mem_x 0 0 0 l r
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_mem_x_oai
