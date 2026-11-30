-- Prove2me | solution 1 for GlobalTheory.T.finite_irrCharacters_and_finsum_centralIdempotents_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:36:51.098152+00:00
-- url     : https://prove2.me/submissions/e397a07b-9473-41cd-89b2-febc0012f70e

import Mathlib
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Theorems.hex_69.hex_b1.Thm_GlobalTheory_GLq_irr_finite_and_finsum_zOf_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [Fintype G] , {χ : G → ℂ | IsIrr χ}.Finite ∧ ∑ᶠ χ ∈ {χ : G → ℂ | IsIrr χ}, zOf χ = 1 := by
  first | exact @GlobalTheory.GLq.irr_finite_and_finsum_zOf_eq_one | exact GlobalTheory.GLq.irr_finite_and_finsum_zOf_eq_one | (intros; apply GlobalTheory.GLq.irr_finite_and_finsum_zOf_eq_one <;> assumption)
end _root_.GlobalTheory.T
