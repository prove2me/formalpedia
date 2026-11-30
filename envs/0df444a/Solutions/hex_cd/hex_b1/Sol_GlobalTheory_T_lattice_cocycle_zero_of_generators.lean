-- Prove2me | solution 1 for GlobalTheory.T.lattice_cocycle_zero_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:48:10.712336+00:00
-- url     : https://prove2.me/submissions/0900e37c-2598-4850-8878-e9b3806c398f

import Mathlib
import Definitions.hex_c0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleZeroOfGenerators
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleZeroOfGeneratorsStatement
import Theorems.hex_81.hex_ff.Thm_GlobalTheory_cocycle_vanish_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (D : Fl g → Pt E g → ℂ), (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, D (l + l') P = D l (transl τ l' P) + D l' P) → (∀ i : Fin g ⊕ Fin g, ∀ P ∈ cov U g, D (Pi.single i (1 : ℝ)) P = 0) → ∀ l ∈ stdLat g, ∀ P ∈ cov U g, D l P = 0 := by
  first | exact @GlobalTheory.cocycle_vanish_stdLat | exact GlobalTheory.cocycle_vanish_stdLat | (intros; apply GlobalTheory.cocycle_vanish_stdLat <;> assumption)
end _root_.GlobalTheory.T
