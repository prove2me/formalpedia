-- Prove2me | solution 1 for Formalism.L2.G.Pend.delEquivH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:19.934404+00:00
-- url     : https://prove2.me/submissions/28f2bddb-f461-43b8-b200-da0f0d5d78dd

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_c1.hex_ef.Thm_Formalism_L2_G_Pend_delEquivH_of
import Theorems.hex_97.hex_8d.Thm_Formalism_L2_G_Pend_numO
import Theorems.hex_f9.hex_96.Thm_Formalism_L2_G_Pend_numE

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution : DelEquivH X Kc := delEquivH_of X Kc (numE X) (numO X)
end Formalism.L2.G.Pend
