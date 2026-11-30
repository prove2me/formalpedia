-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:38:54.792624+00:00
-- url     : https://prove2.me/submissions/e77317f0-7de5-4463-8be0-a08e7b41fc3e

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {n' : ℕ} {TT : Finset (Fin n')} {r L₁ L₂ u M₀ G' N₁ : ℕ} (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) :
    1 ≤ u ∧ (M₀ + 1) * ((6 * r + 1) * u) ≤ n' ∧ (M₀ + 5) * ((6 * r + 1) * u) ≤ G' ∧ u ≤ G' := by
  obtain ⟨_, h2, h3, h4, _⟩ := h
  have a1 : (M₀ + 1) * ((6 * r + 1) * u) ≤ (M₀ + 5) * ((6 * r + 1) * u) := Nat.mul_le_mul_right _ (by omega)
  have a2 : 1 * (1 * u) ≤ (M₀ + 5) * ((6 * r + 1) * u) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega, by omega, by omega, by omega⟩
end Formalism.MainNotions.G.TopChoiceBounds
