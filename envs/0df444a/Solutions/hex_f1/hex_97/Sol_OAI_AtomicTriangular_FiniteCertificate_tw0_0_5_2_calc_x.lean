-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_2_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T06:26:13.342902+00:00
-- url     : https://prove2.me/submissions/7581f912-e68f-424c-bbc1-43b6553f15db

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorWave005
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma tw0_0_5_2_calc_x_oai (j : Fin 31) : taylorWaveBox 0 0 5 2 j = tw0_0_5_2 j := by
  revert j
  decide +kernel

end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_2_calc_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tw0_0_5_2_calc_x_oai
