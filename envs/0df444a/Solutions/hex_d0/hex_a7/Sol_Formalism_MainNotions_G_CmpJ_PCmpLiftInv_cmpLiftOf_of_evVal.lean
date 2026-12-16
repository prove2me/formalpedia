-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCmpLiftInv.cmpLiftOf_of_evVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:55:42.703984+00:00
-- url     : https://prove2.me/submissions/88b1b9ef-be2f-4a86-a3f3-7c0f84081744

import Definitions.hex_8a.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftTw
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_31.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftInv
import Theorems.hex_66.hex_67.Thm_Formalism_MainNotions_G_CmpJ_PCmpLiftInv_cmpInvRaw_holds
import Theorems.hex_4f.hex_6b.Thm_Formalism_MainNotions_G_CmpJ_PCmpLiftTw_cmpLiftOf_of_raw
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLiftInv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl Formalism.MainNotions.G.CmpJ.PCmpLift
  Formalism.MainNotions.G.CmpJ.PCmpLiftDesc Formalism.MainNotions.G.CmpJ.PCmpLiftTw
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PCmpLiftInv
theorem _root_.solution (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (hV : ∀ β, EvValLe S β) : CmpLiftOf S e :=
  cmpLiftOf_of_raw S e hV (cmpInvRaw_holds S e)
end Formalism.MainNotions.G.CmpJ.PCmpLiftInv
