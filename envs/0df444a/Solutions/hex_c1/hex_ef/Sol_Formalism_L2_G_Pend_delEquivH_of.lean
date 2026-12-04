-- Prove2me | solution 1 for Formalism.L2.G.Pend.delEquivH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:23:38.270555+00:00
-- url     : https://prove2.me/submissions/a1ed05d7-8e52-450c-bbd3-ab4b8d2fdc6a

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_59.hex_c9.Thm_Formalism_L2_G_Pend_delF_equiv
import Theorems.hex_2a.hex_6e.Thm_Formalism_L2_G_Pend_cB_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (hE : NumE X) (hO : NumO X) : DelEquivH X Kc := fun j A G f hG hOd => by
  rw [← cB_eq X Kc hE hO j A]
  exact delF_equiv X Kc j A G f hG hOd
end Formalism.L2.G.Pend
