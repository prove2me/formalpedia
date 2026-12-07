-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.dBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:10.699744+00:00
-- url     : https://prove2.me/submissions/edcf4cf6-11fb-4af3-aff5-80951dd8cd2e

import Definitions.hex_59.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundA
import Definitions.hex_eb.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundB
import Theorems.hex_2c.hex_d5.Thm_PositivityTheory_Rg_Sw_Glob_dBoundPQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : DBound := by
  intro m n ε t c e X hc ht
  exact dBoundPQ m n ε t c e (cnt (epsT t ε) true) (cnt (epsT t ε) false) X hc ht
end PositivityTheory.Rg.Sw.Glob
