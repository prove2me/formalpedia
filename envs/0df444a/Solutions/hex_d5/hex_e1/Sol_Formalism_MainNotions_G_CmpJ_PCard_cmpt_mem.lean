-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.cmpt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:21:11.2276+00:00
-- url     : https://prove2.me/submissions/bc45ce8e-c551-45c3-920d-7b008e4d8e68

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
open Classical
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution (S : StepIn M i hi G) (β : S.Ch) (a : S.cmpt β) : β ∈ chs S :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.eC ⟨β, a⟩, Finset.mem_univ _, by rw [Equiv.symm_apply_apply]⟩)
end Formalism.MainNotions.G.CmpJ.PCard
