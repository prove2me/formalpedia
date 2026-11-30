-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_TopChoiceBounds_fill_nonneg__dbc5e6091074
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:24.215131+00:00
-- url     : https://prove2.me/submissions/3566805e-4795-473e-8270-61b94c268e31

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_13.hex_97.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_x_pos__c56f6078d2a4
import Theorems.hex_a7.hex_48.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_one_le_b__0988345f7633
import Theorems.hex_85.hex_fd.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_scale_b__nonneg__2716e6d3b93d
import Theorems.hex_a7.hex_37.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_w___nonneg__5c94791f9981
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (j : ℕ) (z : Bool × HH D) : 0 ≤ fill X (bL L) j z := by
  have hb := scale_b'_nonneg₂ L.sc
  have hx := x_pos₂ L.sc
  unfold fill
  by_cases ht : z.1 = false ∧ z.2 ∈ D.host.TT
  · rw [if_pos ht]
    have h1 := (X.off_top j z ht).1
    have h2 : L.sc.b' ≤ (bL L z.2 : ℝ) := by
      unfold bL
      rw [dif_pos ht.2]
      exact L.bT_ge _
    have h3 : 0 ≤ L.sc.b' / L.sc.x := div_nonneg hb hx.le
    linarith
  · rw [if_neg ht]
    by_cases hth : IsThickPl D z
    · have := (X.off_thick j z hth).1
      have := one_le_b₂ L.sc
      linarith
    · have := (X.off_thin j z ⟨ht, hth⟩).1
      have := w''_nonneg₂ L.sc D.R.n
      linarith
end Formalism.MainNotions.G.TopChoiceBounds
