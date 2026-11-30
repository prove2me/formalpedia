-- Prove2me | solution 1 for GlobalTheory.T.faithful_rep_mulVec_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:30.899804+00:00
-- url     : https://prove2.me/submissions/f0d98d01-d8e1-4390-bc06-ab01c59858c3

import Mathlib
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulRepMulVecInjective
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_05.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulRepMulVecInjectiveStatement
import Theorems.hex_e0.hex_43.Thm_P2M_GlobalTheory_torsionFree_of_finite_domain_action__36389dbe9429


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
theorem _root_.solution : ∀ (R Λ : Type) [CommRing R] [IsDomain R] [CommRing Λ] [IsDomain Λ] [Algebra R Λ] [Module.Finite R Λ] [FaithfulSMul R Λ] (h : ℕ) (ρ : Λ →ₐ[R] Matrix (Fin h) (Fin h) R) (a : Λ) (x : Fin h → R), a ≠ 0 → (ρ a).mulVec x = 0 → x = 0 := by
  first | exact @GlobalTheory.torsionFree_of_finite_domain_action' | exact GlobalTheory.torsionFree_of_finite_domain_action' | (intros; apply GlobalTheory.torsionFree_of_finite_domain_action' <;> assumption)
end _root_.GlobalTheory.T
