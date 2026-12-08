-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_all_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:13:57.06734+00:00
-- url     : https://prove2.me/submissions/b1fabf34-608a-469c-9b19-6362100052c5

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_42.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_adjoint_integrality
import Theorems.hex_c6.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_family_of_adjoint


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
theorem _root_.solution : Link3F := branching_family_of_adjoint adjoint_integrality
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
