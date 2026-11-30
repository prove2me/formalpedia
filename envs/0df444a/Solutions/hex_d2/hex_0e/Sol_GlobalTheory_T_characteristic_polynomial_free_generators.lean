-- Prove2me | solution 1 for GlobalTheory.T.characteristic_polynomial_free_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:31:23.770892+00:00
-- url     : https://prove2.me/submissions/6cdcc565-6e9c-4acb-87d6-09707e6ab9f1

import Mathlib
import Definitions.hex_f9.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacteristicPolynomialFreeGenerators
import Definitions.hex_f3.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacteristicPolynomialFreeGeneratorsStatement
import Theorems.hex_16.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_charpoly_condition_gives_free_char_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (k W : Type) [Field k] [CharZero k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (r : ℕ) (ρ : 𝓞 E →+* Module.End k W), (∀ a : 𝓞 E, (ρ a).charpoly = ((Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom k)) ^ r) → ∃ x : Fin r → W, LinearIndependent k (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ρ (RingOfIntegers.basis E q.2) (x q.1)) ∧ Submodule.span k (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ρ (RingOfIntegers.basis E q.2) (x q.1)) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.charpoly_condition_gives_free_char_zero | exact GlobalTheory.CompanionTheory.Ar.Flat.charpoly_condition_gives_free_char_zero | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.charpoly_condition_gives_free_char_zero <;> assumption)
end _root_.GlobalTheory.T
