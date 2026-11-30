-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.Supp.idem_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:02:45.683476+00:00
-- url     : https://prove2.me/submissions/ecb7c46b-83a1-4f03-bddd-22b272be4911

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SaGen.Supp
theorem _root_.solution {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {a : AF F}
    (ha : IsPlacesIdem S₁ S₂ a) : a * a = a := by
  refine adele_ext (funext fun w => ?_) (finAdele_ext fun v => ?_)
  · rw [map_mul]
    change fstA F a w * fstA F a w = fstA F a w
    by_cases h : w ∈ S₁
    · rw [ha.1 w h, one_mul]
    · rw [ha.2.1 w h, zero_mul]
  · rw [map_mul, map_mul]
    by_cases h : v ∈ S₂
    · rw [ha.2.2.1 v h, one_mul]
    · rw [ha.2.2.2 v h, zero_mul]
end GlobalTheory.CompanionTheory.SaGen.Supp
