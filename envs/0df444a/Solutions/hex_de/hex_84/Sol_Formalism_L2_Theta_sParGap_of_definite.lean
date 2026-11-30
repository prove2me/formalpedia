-- Prove2me | solution 1 for Formalism.L2.Theta.sParGap_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:58.480436+00:00
-- url     : https://prove2.me/submissions/b0b3f2a8-e662-4e6a-9b38-586d024fe1e5

import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_2d.hex_e6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_NoncompactGapAtLeastRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open Formalism Formalism.L2 Formalism.L2.Theta
namespace Formalism.L2.Theta
theorem _root_.solution {n p q : ℕ} (h : p = 0 ∨ q = 0) (S : SPar) : SParGap n p q S := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
end Formalism.L2.Theta
