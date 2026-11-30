-- Prove2me | solution 1 for Formalism.L2.G.Pend.det_yMat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:01:06.104329+00:00
-- url     : https://prove2.me/submissions/a77b6b51-c8e8-47dc-9e91-a443873f6f6d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Theorems.hex_20.hex_97.Thm_Formalism_L2_G_Pend_evPt_yMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) : (yMat X Kc j v s).det ≠ 0 := by
  intro h0
  have := RingHom.map_det (evPt X Kc j) (yMat X Kc j v s)
  rw [h0, map_zero, evPt_yMat, Matrix.det_one] at this
  exact zero_ne_one this
end Formalism.L2.G.Pend
