-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_10_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:09:59.325457+00:00
-- url     : https://prove2.me/submissions/aae44d50-a7e5-4d9e-9605-f0b44c6aa38a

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 3 10 j = tw0_0_3_10 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
