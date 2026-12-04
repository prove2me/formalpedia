-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.intF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:16:03.506667+00:00
-- url     : https://prove2.me/submissions/15888aa5-b323-4856-94b2-a21fb7e05a9f

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {a z : AF F} (ha : IntF a) (hz : ∀ v, evFin F v z ∈ v.adicCompletionIntegers F) : IntF (a * z) := by
  refine ⟨?_, fun v => ?_⟩
  · change a.1 * z.1 = 0
    rw [ha.1, zero_mul]
  · rw [map_mul]
    exact mul_mem (ha.2 v) (hz v)
end PositivityTheory.ThKF0.Grow.Ht
