-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.Core.posCompat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:21.564576+00:00
-- url     : https://prove2.me/submissions/744b6254-8ebb-45f4-8be8-fcb487c95bb1

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Theorems.hex_2f.hex_22.Thm_Formalism_L2_G_Cmp_tPos_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G}
open Formalism.MainNotions.G.CmpJ.StepIn
namespace Formalism.MainNotions.G.CmpJ.StepIn
namespace Core
theorem _root_.solution {e : D.what₂.LL →+* G.Kf} {β : S.Ch} (H : S.Core e β) :
    PosCompat G e (S.loc β).iw (fun v s => tPos (sigD D) (tEL D) S.pos v s) := by
  intro v s x
  rw [tPos_apply]
  exact H.pos_emb v s x
end Core
end Formalism.MainNotions.G.CmpJ.StepIn
