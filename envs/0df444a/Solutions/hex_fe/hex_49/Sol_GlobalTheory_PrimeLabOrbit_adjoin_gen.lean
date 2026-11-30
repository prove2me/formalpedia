-- Prove2me | solution 1 for GlobalTheory.PrimeLabOrbit.adjoin_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:17:35.500903+00:00
-- url     : https://prove2.me/submissions/22acf7f9-d55a-492b-b343-4ffa521be229

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonicIrreducibleInjectRegularCharacterOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.PrimeLabOrbit
variable {g : ℕ} [hg : Fact g.Prime]
variable {d : ℕ} {P : (ZMod g)[X]} (hP : IsPrimeLab d P)
include hP
namespace GlobalTheory.PrimeLabOrbit
theorem _root_.solution : ∀ y : AdjoinRoot P, ∃ Q : (ZMod g)[X], aeval (AdjoinRoot.root P) Q = y := by
  intro y
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨Q, AdjoinRoot.aeval_eq Q⟩
end GlobalTheory.PrimeLabOrbit
