-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.restCloudB_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:46:53.849324+00:00
-- url     : https://prove2.me/submissions/6c7e6a19-2fd7-42bb-9b0b-79db63893372

import Definitions.hex_44.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_VFlatSupported
import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
import Theorems.hex_93.hex_53.Thm_Formalism_MainNotions_TestSideCounting_restRho_of_top
import Theorems.hex_47.hex_7b.Thm_Formalism_MainNotions_TestSideCounting_restCloudB_of_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : RestRhoTop D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_rho D CLa Ck Crk Cdeg (restRho_of_top D CLa Ck Crk Cdeg h)
end Formalism.MainNotions.TestSideCounting
