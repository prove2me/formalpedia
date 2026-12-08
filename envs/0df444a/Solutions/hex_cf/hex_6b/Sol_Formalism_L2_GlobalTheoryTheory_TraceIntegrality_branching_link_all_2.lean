-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:12:05.169175+00:00
-- url     : https://prove2.me/submissions/ea696b13-ad6a-4443-b55e-cc46c4691a6d

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_42.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adjoint_integrality
import Theorems.hex_99.hex_ec.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_of_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution : Link3 := branching_link_of_adjoint adjoint_integrality
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
