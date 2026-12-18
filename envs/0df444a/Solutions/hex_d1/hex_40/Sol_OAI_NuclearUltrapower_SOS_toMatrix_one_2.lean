-- Prove2me | solution 2 for OAI.NuclearUltrapower.SOS.toMatrix_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:21:03.455345+00:00
-- url     : https://prove2.me/submissions/6cafa398-ffa1-4aaa-a60b-540bf44ecf11

import Mathlib
import Definitions.hex_ee.hex_25.Def_OAIQ019N039

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

attribute [-instance] _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instInvolutiveStarMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instSeminormedRingMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instStarAddMonoidMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.GroupStarAlgebra.instStarMonoidAlgebraComplex_solutions _root_.OAI.NuclearUltrapower.UniversalCompletion.completionInvolutiveStar _root_.OAI.NuclearUltrapower.UniversalCompletion.completionNormedAlgebra _root_.OAI.NuclearUltrapower.UniversalCompletion.completionStar _root_.OAI.NuclearUltrapower.UniversalCompletion.completionStarRing _root_.OAI.NuclearUltrapower.lp_finiteDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

namespace NuclearUltrapower.SOS

theorem _root_.solution : toMatrix matOne = 1 := by
  decide

end NuclearUltrapower.SOS

end

end OAI
end
