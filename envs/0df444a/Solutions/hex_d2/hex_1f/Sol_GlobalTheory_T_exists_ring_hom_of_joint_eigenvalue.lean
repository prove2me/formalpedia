-- Prove2me | solution 1 for GlobalTheory.T.exists_ring_hom_of_joint_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:28:53.215557+00:00
-- url     : https://prove2.me/submissions/6be98e22-3c5b-45d5-a68c-603da81d464c

import Mathlib
import Definitions.hex_d8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfJointEigenvalue
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ac.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfJointEigenvalueStatement
import Theorems.hex_c4.hex_ba.Thm_GlobalTheory_jointEigen_ringHom_toIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h : ℕ), v.Integers O → ∀ (ρ : Λ →+* Matrix (Fin h) (Fin h) O) (χ : Λ → C), (⨅ a : Λ, Module.End.eigenspace (Matrix.toLin' ((ρ a).map (algebraMap O C))) (χ a)) ≠ ⊥ → ∃ σ : Λ →+* O, ∀ a, algebraMap O C (σ a) = χ a := by
  first | exact @GlobalTheory.jointEigen_ringHom_toIntegers | exact GlobalTheory.jointEigen_ringHom_toIntegers | (intros; apply GlobalTheory.jointEigen_ringHom_toIntegers <;> assumption)
end _root_.GlobalTheory.T
