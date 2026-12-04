-- Prove2me | solution 1 for GlobalTheory.T.ncard_generic_irreducible_characters_GLn_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:06:08.633867+00:00
-- url     : https://prove2.me/submissions/60e1c967-ab1a-45d7-a877-1fd55101461d

import Mathlib
import Definitions.hex_c4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardGenericIrreducibleCharactersGLnLe
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardGenericIrreducibleCharactersGLnLeStatement
import Theorems.hex_0f.hex_fc.Thm_GlobalTheory_GLq_card_generic_irr_le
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ n : ℕ, 0 < n → Set.ncard {ρ : Gn g n → ℂ | IsIrr ρ ∧ wh ψ ρ ≠ 0} ≤ g ^ n - g ^ (n - 1) := by
  first | exact @GlobalTheory.GLq.card_generic_irr_le | (intros; apply GlobalTheory.GLq.card_generic_irr_le <;> all_goals assumption)
