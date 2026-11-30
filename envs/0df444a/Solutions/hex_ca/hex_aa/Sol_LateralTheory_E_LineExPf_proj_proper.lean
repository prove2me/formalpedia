-- Prove2me | solution 1 for LateralTheory.E.LineExPf.proj_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:01:33.85019+00:00
-- url     : https://prove2.me/submissions/366b5af3-ee59-4876-ae22-febdf28432dd

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_1e.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_LineExPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.LineExPf
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.E.LineExPf
theorem _root_.solution : IsProper (Proj.toSpecZero 𝒜) := inferInstance
end LateralTheory.E.LineExPf
