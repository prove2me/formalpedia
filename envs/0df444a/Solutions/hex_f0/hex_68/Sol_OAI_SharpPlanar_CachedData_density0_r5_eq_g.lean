-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.density0_r5_eq_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:44:21.578048+00:00
-- url     : https://prove2.me/submissions/6d3cfd3e-a7c4-4fb7-a3f4-3efbadceb8b7

import Mathlib
import Definitions.hex_6f.hex_6d.Def_OAIQ098G394
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Theorems.hex_9c.hex_d4.Thm_OAI_SharpPlanar_CachedData_density0_r5_10_eq_g
import Theorems.hex_75.hex_54.Thm_OAI_SharpPlanar_CachedData_density0_r5_11_eq_g
import Theorems.hex_e4.hex_fd.Thm_OAI_SharpPlanar_CachedData_density0_r5_12_eq_g
import Theorems.hex_b2.hex_41.Thm_OAI_SharpPlanar_CachedData_density0_r5_13_eq_g
import Theorems.hex_e1.hex_06.Thm_OAI_SharpPlanar_CachedData_density0_r5_14_eq_g
import Theorems.hex_01.hex_5c.Thm_OAI_SharpPlanar_CachedData_density0_r5_15_eq_g
import Theorems.hex_61.hex_d2.Thm_OAI_SharpPlanar_CachedData_density0_r5_1_eq_g
import Theorems.hex_5c.hex_c0.Thm_OAI_SharpPlanar_CachedData_density0_r5_2_eq_g
import Theorems.hex_5c.hex_ff.Thm_OAI_SharpPlanar_CachedData_density0_r5_3_eq_g
import Theorems.hex_a4.hex_ff.Thm_OAI_SharpPlanar_CachedData_density0_r5_4_eq_g
import Theorems.hex_8c.hex_9f.Thm_OAI_SharpPlanar_CachedData_density0_r5_5_eq_g
import Theorems.hex_be.hex_94.Thm_OAI_SharpPlanar_CachedData_density0_r5_6_eq_g
import Theorems.hex_d6.hex_8e.Thm_OAI_SharpPlanar_CachedData_density0_r5_7_eq_g
import Theorems.hex_b0.hex_48.Thm_OAI_SharpPlanar_CachedData_density0_r5_8_eq_g
import Theorems.hex_e6.hex_92.Thm_OAI_SharpPlanar_CachedData_density0_r5_9_eq_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensity0Panel5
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
lemma density0_r5_0_eq : ∀ k : Fin 16, density0Expr 5 0 k = density0_r5_0 k := by decide +kernel
lemma density0_r5_eq_g_oai (i k : Fin 16) : density0Expr 5 i k = density0_r5 i k := by
  fin_cases i
  · exact density0_r5_0_eq k
  · exact density0_r5_1_eq_g k
  · exact density0_r5_2_eq_g k
  · exact density0_r5_3_eq_g k
  · exact density0_r5_4_eq_g k
  · exact density0_r5_5_eq_g k
  · exact density0_r5_6_eq_g k
  · exact density0_r5_7_eq_g k
  · exact density0_r5_8_eq_g k
  · exact density0_r5_9_eq_g k
  · exact density0_r5_10_eq_g k
  · exact density0_r5_11_eq_g k
  · exact density0_r5_12_eq_g k
  · exact density0_r5_13_eq_g k
  · exact density0_r5_14_eq_g k
  · exact density0_r5_15_eq_g k
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.density0_r5_eq_g_oai := @OAI.SharpPlanar.CachedData.density0_r5_eq_g_oai
