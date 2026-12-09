-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restXi_of_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:16.241508+00:00
-- url     : https://prove2.me/submissions/0ef97c7e-dd28-49c1-bb5a-a29fc1532673

import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_8b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_XiStepNOfP
import Theorems.hex_88.hex_7b.Thm_Formalism_MainNotions_TestSideCounting_restXiN_of_P
import Theorems.hex_b9.hex_1c.Thm_Formalism_MainNotions_TestSideCounting_restXi_of_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CH CE C6 C18 : ℝ)
    (hP : RestXiP D CLa Ck Crk Cdeg CH CE C6 C18) : RestXi D CLa Ck Crk Cdeg CH CE C6 C18 :=
  restXi_of_N D CLa Ck Crk Cdeg CH CE C6 C18 (restXiN_of_P D CLa Ck Crk Cdeg CH CE C6 C18 hP)
end Formalism.MainNotions.TestSideCounting
