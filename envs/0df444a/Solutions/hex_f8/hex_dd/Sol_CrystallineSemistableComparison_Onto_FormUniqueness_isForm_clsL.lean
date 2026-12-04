-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.isForm_clsL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:46:13.370961+00:00
-- url     : https://prove2.me/submissions/7f23fe5c-c181-40c7-ae73-41ad17aafade

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_d9.hex_06.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_clsL_eq
import Theorems.hex_c4.hex_37.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_form_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution (Λ₀ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) :
    IsForm q V g₀ g (clsL q V Λ₀ g₀ g) := fun Λ =>
  ⟨mkC (FL q V Λ g₀ g) (FL_mem Λ g₀ g), mkC_cocycle _ _ (FL_dmem Λ g₀ g), clsL_eq Λ₀ Λ g₀ g,
    fun s => congrArg (Ideal.Quotient.mk _) (form_eq Λ g₀ g s).symm⟩
end CrystallineSemistableComparison.Onto.FormUniqueness
