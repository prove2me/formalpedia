-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_13_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:15:16.999256+00:00
-- url     : https://prove2.me/submissions/19048cdc-b5f4-4e53-ba29-6d6e9164bc14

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 3 13 j = tw0_0_3_13 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
