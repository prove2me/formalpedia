-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:22:18.95596+00:00
-- url     : https://prove2.me/submissions/e141a682-35d9-4956-864b-135289e9010f

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_56.hex_78.Thm_Formalism_L2_G_finrank_span_le
import Theorems.hex_4c.hex_c8.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_li
import Theorems.hex_d4.hex_67.Thm_Formalism_MainNotions_G_CmpJ_StepIn_cmpJ_mem_span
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
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution [IsFractionRing G.O G.Kf] [Module.Finite G.O G.M] (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf)
    (H : ∀ β, S.Core e β) (hS : BlockRationalityField) (w : D.what₂.places.Pl) (hw : S.okW w) (hloc : S.ValIntJ e w) :
    Fintype.card (M.lat i).ι ≤ finrank G.O G.M := by
  have hli := StepIn.cmpJ_li (S := S) e H hS
  have hmem := fun a => StepIn.cmpJ_mem_span (S := S) e H hS w hw hloc ((M.lat i).b a)
  have hli' : LinearIndependent G.Kf fun a => (⟨_, hmem a⟩ : Submodule.span G.Kf (G.M : Set G.Fn)) :=
    LinearIndependent.of_comp (Submodule.span G.Kf (G.M : Set G.Fn)).subtype hli
  have h1 := hli'.cardinal_le_rank
  have h2 := Formalism.L2.G.finrank_span_le (Kf := G.Kf) G.M
  rw [Cardinal.mk_fintype] at h1
  exact_mod_cast h1.trans h2
end Formalism.MainNotions.G.CmpJ.PCard
