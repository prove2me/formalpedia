-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density1_r3_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:55:01.549048+00:00
-- url     : https://prove2.me/submissions/49637f0f-52b7-4ace-a4f8-127a9d7ffad6

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Definitions.hex_8a.hex_7f.Def_OAIQ098G405
import Theorems.hex_28.hex_ae.Thm_OAI_SharpPlanar_CachedData_density1_r3_10_eq_g
import Theorems.hex_8e.hex_b4.Thm_OAI_SharpPlanar_CachedData_density1_r3_11_eq_g
import Theorems.hex_3c.hex_85.Thm_OAI_SharpPlanar_CachedData_density1_r3_12_eq_g
import Theorems.hex_32.hex_48.Thm_OAI_SharpPlanar_CachedData_density1_r3_13_eq_g
import Theorems.hex_e4.hex_07.Thm_OAI_SharpPlanar_CachedData_density1_r3_14_eq_g
import Theorems.hex_bb.hex_3f.Thm_OAI_SharpPlanar_CachedData_density1_r3_15_eq_g
import Theorems.hex_1f.hex_f2.Thm_OAI_SharpPlanar_CachedData_density1_r3_1_eq_g
import Theorems.hex_dc.hex_8d.Thm_OAI_SharpPlanar_CachedData_density1_r3_2_eq_g
import Theorems.hex_c9.hex_4f.Thm_OAI_SharpPlanar_CachedData_density1_r3_3_eq_g
import Theorems.hex_a7.hex_b4.Thm_OAI_SharpPlanar_CachedData_density1_r3_4_eq_g
import Theorems.hex_4d.hex_af.Thm_OAI_SharpPlanar_CachedData_density1_r3_5_eq_g
import Theorems.hex_bf.hex_dc.Thm_OAI_SharpPlanar_CachedData_density1_r3_6_eq_g
import Theorems.hex_97.hex_c7.Thm_OAI_SharpPlanar_CachedData_density1_r3_7_eq_g
import Theorems.hex_99.hex_1d.Thm_OAI_SharpPlanar_CachedData_density1_r3_8_eq_g
import Theorems.hex_c9.hex_64.Thm_OAI_SharpPlanar_CachedData_density1_r3_9_eq_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity1Panel3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite interval certificates for the planar Fourier construction

These rational enclosures certify the numerical bounds in the sharp planar
Fourier construction of OpenAI. All interval endpoints are exact integers.
-/

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma density1_r3_0_eq : ∀ k : Fin 16, density1Expr 3 0 k = density1_r3_0 k := by decide +kernel
lemma density1_r3_eq_g_oai (i k : Fin 16) : density1Expr 3 i k = density1_r3 i k := by
  fin_cases i
  · exact density1_r3_0_eq k
  · exact density1_r3_1_eq_g k
  · exact density1_r3_2_eq_g k
  · exact density1_r3_3_eq_g k
  · exact density1_r3_4_eq_g k
  · exact density1_r3_5_eq_g k
  · exact density1_r3_6_eq_g k
  · exact density1_r3_7_eq_g k
  · exact density1_r3_8_eq_g k
  · exact density1_r3_9_eq_g k
  · exact density1_r3_10_eq_g k
  · exact density1_r3_11_eq_g k
  · exact density1_r3_12_eq_g k
  · exact density1_r3_13_eq_g k
  · exact density1_r3_14_eq_g k
  · exact density1_r3_15_eq_g k
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density1_r3_eq_g_oai := @OAI.SharpPlanar.CachedData.density1_r3_eq_g_oai
