-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.inert_primes_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:35:05.863559+00:00
-- url     : https://prove2.me/submissions/995d8445-658a-4444-9a5d-ced4415ed068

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
import Theorems.hex_77.hex_b7.Thm_Formalism_BasicNotions_primeClass_eq_inert_iff
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) : CornerGLContinuity.EstimatedPrimesExceedScale D L := by
  intro p hp hc0
  by_contra h
  have h := not_lt.mp h
  have hp4 : p ≤ D.host.splitBound := le_trans (Nat.le_floor h) L.split_tie
  have hc0' : D.host.cls p = PrimeClass.inertClass := hc0
  obtain ⟨hs, -, -, hj', -⟩ := (primeClass_eq_inert_iff D.host.toHostRaw).1 hc0'
  have hne2 : p ≠ 2 := by
    rintro rfl
    exact hs D.host.two_mem_small
  exact hj' (D.host.split_small p hp hne2 hp4)
end Formalism.MainNotions.G.TopChoiceBounds
