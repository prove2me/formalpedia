-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_2_0_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:00:16.192103+00:00
-- url     : https://prove2.me/submissions/a1af51c8-d91e-40d8-a30a-a8a931dbc536

import Mathlib
import Definitions.hex_e0.hex_6a.Def_OAIQ257X025

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 2 0 j = tw0_0_2_0 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
