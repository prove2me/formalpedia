-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PFormsCl.formsOnClassOf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:54:21.25124+00:00
-- url     : https://prove2.me/submissions/baf243f1-483d-49a5-a999-c4c3408c95ae

import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
import Theorems.hex_50.hex_38.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foForm_mem
import Theorems.hex_ab.hex_2f.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foForm_self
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PFormsCl
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms MvPolynomial NumberField IsDedekindDomain
open Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PFormsCl
theorem _root_.solution (S : StepIn M i hi G) : FormsOnClassOf S := by
  intro β c v hv
  refine Submodule.mem_map.2 ⟨_, Submodule.mem_map.2 ⟨_, foForm_mem hv.2 hv.1, rfl⟩, ?_⟩
  exact foForm_self hv.2
end Formalism.MainNotions.G.CmpJ.PFormsCl
