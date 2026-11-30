-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bg_scale_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:46.955139+00:00
-- url     : https://prove2.me/submissions/49c530ea-026f-4cbe-b000-2cd1187fe797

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
theorem _root_.solution {ϖ ϖ' : O} (h : Irreducible ϖ) (h' : Irreducible ϖ') (z : ℤ) (N : Submodule O V) :
    scale ((algebraMap O Kf ϖ) ^ z) N ≤ scale ((algebraMap O Kf ϖ') ^ z) N := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := bg_mem_scale.mp hx
  obtain ⟨c, hc⟩ := IsDiscreteValuationRing.associated_of_irreducible O h' h

  refine bg_mem_scale.mpr ⟨((c ^ z : Oˣ) : O) • n, N.smul_mem _ hn, ?_⟩
  have e1 : algebraMap O Kf ((c ^ z : Oˣ) : O) = (algebraMap O Kf (c : O)) ^ z := by
    have h2 : ((Units.map (algebraMap O Kf : O →* Kf) (c ^ z) : Kfˣ) : Kf) =
        (((Units.map (algebraMap O Kf : O →* Kf) c) ^ z : Kfˣ) : Kf) := by rw [map_zpow]
    rw [Units.val_zpow_eq_zpow_val] at h2
    exact h2
  rw [← algebraMap_smul Kf ((c ^ z : Oˣ) : O) n, smul_smul, e1, ← mul_zpow, ← map_mul, hc]
end Formalism.MainNotions.G.TopChoiceBounds
