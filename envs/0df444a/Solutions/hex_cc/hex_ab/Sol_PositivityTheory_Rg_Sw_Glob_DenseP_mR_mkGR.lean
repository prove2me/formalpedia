-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DenseP.mR_mkGR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:56:01.489054+00:00
-- url     : https://prove2.me/submissions/1ac26ec7-f5b9-44e2-8cb8-898703f358c8

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.DenseP
theorem _root_.solution (g : M2 n) (hg : InG g) : mR (mkGR g hg) = g := rfl
end PositivityTheory.Rg.Sw.Glob.DenseP
