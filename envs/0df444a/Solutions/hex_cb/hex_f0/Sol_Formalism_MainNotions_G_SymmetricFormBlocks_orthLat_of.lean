-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.orthLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:30.453011+00:00
-- url     : https://prove2.me/submissions/4900b112-495b-4460-85bc-1ca01e48ad3b

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (h1 : OrthBasisLat) (h2 : OrthCount) : OrthLat := by
  intro p _ σ B L W D hp2 hW hLW hfg hsm hadd hsym
  obtain ⟨m, f, hfL, hli, hspan, horth⟩ := h1 p σ B L W hp2 hW hLW hfg hsm hadd hsym
  exact h2 p σ B L W D hW hLW hsm hadd hsym m f hfL hli hspan horth
end Formalism.MainNotions.G.SymmetricFormBlocks
