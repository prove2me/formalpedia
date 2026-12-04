-- Prove2me | solution 1 for GlobalTheory.T.label_unique_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:46:51.942697+00:00
-- url     : https://prove2.me/submissions/36b15787-5b04-42a7-954d-fe05156310ad

import Mathlib
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Theorems.hex_e5.hex_c2.Thm_GlobalTheory_GLp_OneLabel_label_unique
import Theorems.hex_58.hex_9a.Thm_GlobalTheory_GLq_Label_label_unique
import Theorems.hex_d5.hex_a0.Thm_GlobalTheory_GLq_Model_label_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g), 5 ≤ g → Green → ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V), IsIrrRep π → ∀ f f', HasLab L π f → HasLab L π f' → f = f' := by
  first | exact @GlobalTheory.GLp.OneLabel.label_unique | exact GlobalTheory.GLp.OneLabel.label_unique | (intros; apply GlobalTheory.GLp.OneLabel.label_unique <;> assumption)
end _root_.GlobalTheory.T
