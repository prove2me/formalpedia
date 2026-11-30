-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.mem_tops_on_orbit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:02:31.810053+00:00
-- url     : https://prove2.me/submissions/b1a4bc42-3b39-4071-8ba6-ae48b52f1ca4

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
import Theorems.hex_01.hex_b1.Thm_Formalism_MainNotions_G_TopChoiceBounds_base_point_add_smul
import Theorems.hex_96.hex_7f.Thm_Formalism_MainNotions_G_TopChoiceBounds_base_point_of_representative
import Theorems.hex_e7.hex_51.Thm_Formalism_MainNotions_G_TopChoiceBounds_addOrderOf_pos_shift
import Theorems.hex_51.hex_16.Thm_Formalism_MainNotions_J_frobenius_step_large_order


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
theorem _root_.solution (X : Inst D L) {p : ℕ} (hc : IsResidueClassZero D p) {t0 : HH D} (ht0 : t0 ∈ reps X p) (s : HH D) :
    s ∈ topsOn X p t0 ↔ ∃ y, y < addOrderOf (hP D p) ∧ s = t0 + y • hP D p ∧ s ∈ D.host.TT := by
  unfold topsOn
  rw [Finset.mem_filter, J.frobenius_step_large_order hc]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := X.bs_orb (hP D p) s
    refine ⟨i % addOrderOf (hP D p), Nat.mod_lt _ (addOrderOf_pos_shift _), ?_, h1⟩
    rw [mod_addOrderOf_nsmul, ← h2, hi]
  · rintro ⟨y, _, rfl, h2⟩
    exact ⟨h2, by rw [base_point_add_smul, base_point_of_representative X hc ht0]⟩
end Formalism.MainNotions.G.TopChoiceBounds
