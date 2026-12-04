-- Prove2me | solution 1 for GlobalTheory.SWQ.FZero.bdd_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:26.856623+00:00
-- url     : https://prove2.me/submissions/5b200002-ef34-4a0c-b0d4-cf04e3d61bda

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_ae.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyRealSelfAnnihilatorAdeleCharacterStatement
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_22.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeff
import Theorems.hex_a3.hex_3a.Thm_GlobalTheory_SWQ_FZero_rat_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal ComplexConjugate Pointwise
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FZero
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SWQ.FZero
theorem _root_.solution {K : Set (Fin N → AF F)} (hK : IsCompact K) (hKc : ∀ u, ∃ ξ, u - rat ξ ∈ K)
    (g : (Fin N → AF F) → ℂ) (hg : Continuous g) (hp : ∀ ξ u, g (rat ξ + u) = g u) :
    ∃ C, ∀ u, ‖g u‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun u => ?_⟩
  obtain ⟨ξ, hξ⟩ := hKc u
  have e : g (u - rat ξ) = g u := by
    rw [show u - rat ξ = rat (-ξ) + u by rw [rat_neg]; abel, hp]
  rw [← e]
  exact hC _ hξ
end GlobalTheory.SWQ.FZero
