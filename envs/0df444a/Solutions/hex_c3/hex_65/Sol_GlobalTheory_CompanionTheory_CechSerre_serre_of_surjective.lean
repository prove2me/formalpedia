-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.serre_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:40.904812+00:00
-- url     : https://prove2.me/submissions/fe169e64-4d13-4f27-9924-52880ae6f4e0

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (𝒮 : Serre.{w} R)
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution {M N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hM : 𝒮.P M) : 𝒮.P N := by
  refine 𝒮.mid M N PUnit.{w + 1} f 0 ?_ hM (𝒮.zero _ inferInstance)
  intro x
  constructor
  · intro _
    exact hf x
  · rintro _
    rfl
end GlobalTheory.CompanionTheory.CechSerre
