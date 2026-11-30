-- Prove2me | solution 1 for GlobalTheory.T.classification_of_special_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:44.476544+00:00
-- url     : https://prove2.me/submissions/ce6eefec-04fa-4b11-adc9-4fd1315e989e

import Mathlib
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitaryStatement
import Theorems.hex_ed.hex_55.Thm_GlobalTheory_SUtoU_classF_of_classS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ ε : Fin n → Bool, ClassS ε → ClassF ε := by
  first | exact @GlobalTheory.SUtoU.classF_of_classS | exact GlobalTheory.SUtoU.classF_of_classS | (intros; apply GlobalTheory.SUtoU.classF_of_classS <;> assumption)
end _root_.GlobalTheory.T
