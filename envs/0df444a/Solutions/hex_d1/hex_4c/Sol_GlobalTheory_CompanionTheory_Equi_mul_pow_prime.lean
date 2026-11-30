-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Equi.mul_pow_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:25:55.437458+00:00
-- url     : https://prove2.me/submissions/26679903-014a-4224-9156-6006fafd4e73

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_2b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCosetScaledRiemannSumStatement
import Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
import Definitions.hex_13.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCongruenceRefinementStatement
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetEmptyPlacesLatticeStatement
import Definitions.hex_c0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegralStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Equi
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) (hc : ∀ w ∈ S, ¬ I ≤ w.asIdeal) (k : ℕ) :
    I * v.asIdeal ^ k ≠ ⊥ ∧ ∀ w ∈ S, ¬ I * v.asIdeal ^ k ≤ w.asIdeal := by
  refine ⟨mul_ne_zero hI (pow_ne_zero _ v.ne_bot), fun w hw h => ?_⟩
  rcases w.isPrime.mul_le.1 h with h | h
  · exact hc w hw h
  · have h1 := w.isPrime.le_of_pow_le h
    have h2 : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top h1
    exact hv ((HeightOneSpectrum.ext h2) ▸ hw)
end GlobalTheory.CompanionTheory.Equi
