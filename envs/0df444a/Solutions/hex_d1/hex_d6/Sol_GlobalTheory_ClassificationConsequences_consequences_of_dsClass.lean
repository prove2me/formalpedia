-- Prove2me | solution 1 for GlobalTheory.ClassificationConsequences.consequences_of_dsClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:16:31.400254+00:00
-- url     : https://prove2.me/submissions/cf51f542-78b2-4fc7-9a4b-4e592f83c1e8

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Theorems.hex_06.hex_18.Thm_GlobalTheory_ClassificationConsequences_dsExhaust_of_dsClass
import Theorems.hex_85.hex_e0.Thm_GlobalTheory_ClassificationConsequences_dsInfChar_of_dsClass
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_ClassificationConsequences_strictLow_of_dsClass
import Theorems.hex_4c.hex_85.Thm_GlobalTheory_LowestKTypeDetermines_dsExists_of_dsClass
import Theorems.hex_b9.hex_8c.Thm_GlobalTheory_LowestKTypeDetermines_dsUnique_of_dsClass
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_LowestKTypeDetermines_kTypesAbove_of_dsClass
import Theorems.hex_47.hex_ce.Thm_GlobalTheory_LowestKTypeDetermines_lowKMultOne_of_dsClass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ClassificationConsequences
open GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace GlobalTheory.ClassificationConsequences
theorem _root_.solution :
    DSClass → DSExists ∧ DSExhaust ∧ DSUnique ∧ DSInfChar ∧ LowKMultOne ∧ KTypesAbove ∧ StrictLow := by
  intro h
  exact ⟨dsExists_of_dsClass h, dsExhaust_of_dsClass h, dsUnique_of_dsClass h, dsInfChar_of_dsClass h,
    lowKMultOne_of_dsClass h, kTypesAbove_of_dsClass h, strictLow_of_dsClass h⟩
end GlobalTheory.ClassificationConsequences
