-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.curvatureData00_3_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:40:05.762118+00:00
-- url     : https://prove2.me/submissions/96512037-b1a0-43a7-8837-e9cdf6429afa

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_52.hex_b0.Def_OAIQ257X021
import Theorems.hex_16.hex_2c.Thm_OAI_AtomicTriangular_FiniteCertificate_curvatureBox_mem_x

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_CurvatureData00
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma curvatureData00_3_calc (j : Fin 31) : curvatureBox 0 0 3 j=curvatureData00_3 j := by
  revert j
  decide +kernel
lemma curvatureData00_3_pre (j : Fin 31) : (curvatureExpInput 0 0 3 j).normSq.hi ≤ scale*1024^2 := by
  revert j
  decide +kernel
lemma curvatureData00_3_mem_x_oai (j : Fin 31) : (curvatureData00_3 j).Mem (curvatureWave 0 0 (curvaturePoint 3) (frequency j)) := by
  rw [← curvatureData00_3_calc]
  exact curvatureBox_mem_x 0 0 3 j (curvatureData00_3_pre j)
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.curvatureData00_3_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.curvatureData00_3_mem_x_oai
