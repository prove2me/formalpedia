-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Traw_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:33:15.39959+00:00
-- url     : https://prove2.me/submissions/3cdeced0-32b7-4c49-820d-3f6f3256970d

import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
import Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (j : ℕ) (s1 s2 c1 c2 : X.G.Kf) (Ξ : MvPowerSeries (X.ZA j) Y.Kc) (G : (X.Pj j).Xsp) :
    Traw Y j (s1 * c1) (s2 * c2) Ξ G = (c1 * c2) • Traw Y j s1 s2 Ξ G := by
  unfold Traw
  rw [mul_comm s2 c2, mul_smul c2 s2, map_smul, smul_smul, smul_smul]
  congr 1
  ring
end Formalism.MainNotions.FormalGroupSystem.Pf
