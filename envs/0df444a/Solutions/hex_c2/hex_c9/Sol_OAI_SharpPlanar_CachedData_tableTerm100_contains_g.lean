-- Prove2me | solution 1 for OAI.SharpPlanar.CachedData.tableTerm100_contains_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T18:59:38.038495+00:00
-- url     : https://prove2.me/submissions/e4d4a0cb-0a8d-4dd7-9ef4-92ff1cf2eb3f

import Mathlib
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397
import Theorems.hex_b1.hex_86.Thm_OAI_SharpPlanar_CachedData_column100_0_contains_g
import Theorems.hex_8f.hex_9c.Thm_OAI_SharpPlanar_CachedData_column100_1_contains_g
import Theorems.hex_6d.hex_24.Thm_OAI_SharpPlanar_scaled_table_basis_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Certificate_TableDensityExpr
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
lemma tableTerm100_contains_g_oai (a d : Bool) (j : Fin 6) (i k : Fin 16) :
    (tableTerm a d 100 j i k).Contains (((if d then (tableD a 100:ℝ) else (tableC a 100:ℝ)):ℂ)*((fejerWeight (16*i.val+k.val):ℂ)*basisFunction d 100 j.val (quadraturePoint j.val (16*i.val+k.val)))) := by
  cases d
  · exact scaled_table_basis_g (column100_0_contains_g j i k) a
  · exact scaled_table_basis_g (column100_1_contains_g j i k) a
end SharpPlanar.CachedData

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.CachedData.tableTerm100_contains_g_oai := @OAI.SharpPlanar.CachedData.tableTerm100_contains_g_oai
