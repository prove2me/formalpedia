-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.derivOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:14:59.65649+00:00
-- url     : https://prove2.me/submissions/1f30a06f-ea30-4935-807f-339028469c6d

import Definitions.hex_14.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneB
import Definitions.hex_dc.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneC
import Definitions.hex_c2.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOne
import Theorems.hex_b9.hex_1c.Thm_PositivityTheory_Rg_Sw_Glob_curveSt
import Theorems.hex_59.hex_b4.Thm_PositivityTheory_Rg_Sw_Glob_derivOne_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (h : GlobalTheory.Published.WeilThetaConvergence) : DerivOne := derivOne_of h curveSt
end PositivityTheory.Rg.Sw.Glob
