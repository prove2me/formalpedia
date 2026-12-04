-- Prove2me | solution 1 for Formalism.L2.G.Pend.delF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:37:34.024658+00:00
-- url     : https://prove2.me/submissions/edf1be04-b5a2-4965-8f6f-945a37205bde

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Theorems.hex_35.hex_41.Thm_Formalism_L2_G_Pend_delF_apply
import Theorems.hex_8b.hex_ae.Thm_Formalism_L2_G_Pend_polDel_eq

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
theorem _root_.solution (j : ℕ) (G : (X.Pj j).Xsp) (R : DA X Kc j)
    (h : subD X Kc j G * numD X Kc j = denD X Kc j * R) (f : MvPowerSeries (X.ZA j) Kc) :
    delF X Kc j G f = pairD X Kc j R f := by
  rw [delF_apply, polDel_eq X Kc j G R h]
end Formalism.L2.G.Pend
