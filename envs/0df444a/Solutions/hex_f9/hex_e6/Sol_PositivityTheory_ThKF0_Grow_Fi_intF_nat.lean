-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Fi.intF_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:16.038048+00:00
-- url     : https://prove2.me/submissions/d8867fe9-793c-4029-9898-aa3ee3119770

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
open scoped Matrix NNReal ENNReal Classical Pointwise
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow.Fi
theorem _root_.solution {a : AF F} (h : IntF a) (k : ℕ) : IntF ((k : AF F) * a) := by
  refine ⟨?_, fun v => ?_⟩
  · change (k : AF F).1 * a.1 = 0
    rw [h.1, mul_zero]
  · rw [map_mul, map_natCast]
    exact mul_mem (natCast_mem _ k) (h.2 v)
end PositivityTheory.ThKF0.Grow.Fi
