-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.tauLL_of_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:32.109744+00:00
-- url     : https://prove2.me/submissions/0d443b77-f699-4f63-944e-fce634fe24f3

import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Theorems.hex_f3.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_sigma_fix_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.FrobeniusOrbits NumberField
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) {x : D.host.E} (hx : x ∈ D.host.K) : tauLL D τ x = D.embE x := by
  unfold tauLL
  rw [sigma_fix_K D.host (D.eTau τ) hx]
end Formalism.L2.GlobalTheoryTheory
