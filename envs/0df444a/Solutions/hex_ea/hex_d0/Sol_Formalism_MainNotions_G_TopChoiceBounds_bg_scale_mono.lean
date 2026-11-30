-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bg_scale_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:14.833151+00:00
-- url     : https://prove2.me/submissions/80d41205-2336-4b32-b673-c773a1b4bf7b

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
import Theorems.hex_a5.hex_5b.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_mem_scale
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution [IsFractionRing O Kf] {ϖ : O} (h : Irreducible ϖ) {z z' : ℤ} (hz : z' ≤ z) (N : Submodule O V) :
    scale ((algebraMap O Kf ϖ) ^ z) N ≤ scale ((algebraMap O Kf ϖ) ^ z') N := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := bg_mem_scale.mp hx
  obtain ⟨k, hk⟩ := Int.le.dest hz
  have ha : algebraMap O Kf ϖ ≠ 0 := by
    intro h0
    exact h.ne_zero ((IsFractionRing.injective O Kf) (by rw [h0, map_zero]))
  refine bg_mem_scale.mpr ⟨(ϖ ^ k) • n, N.smul_mem _ hn, ?_⟩
  rw [← algebraMap_smul Kf (ϖ ^ k) n, smul_smul, map_pow, ← zpow_natCast, ← zpow_add₀ ha, hk]
end Formalism.MainNotions.G.TopChoiceBounds
