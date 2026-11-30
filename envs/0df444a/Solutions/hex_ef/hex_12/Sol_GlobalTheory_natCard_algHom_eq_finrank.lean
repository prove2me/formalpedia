-- Prove2me | solution 1 for GlobalTheory.natCard_algHom_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:12:50.937995+00:00
-- url     : https://prove2.me/submissions/571214e0-f617-4191-bef3-25bb1a039a7e

import Mathlib
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_dd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NormDetMulProdSqLeOfEntryLe
import Theorems.hex_1b.hex_63.Thm_GlobalTheory_exists_algEquiv_fin_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open Module Algebra
open GlobalTheory
variable {R S : Type*} (E : Type*) [CommRing R] [CommRing S] [Algebra R S] [Field E]
  [Algebra R E] [IsFiniteSplit E (E ⊗[R] S)]
variable [Module.Free R S]
variable (R S)
namespace GlobalTheory
theorem _root_.solution [Nontrivial R] : Nat.card (S →ₐ[R] E) = finrank R S := by
  obtain ⟨n, P, e, -⟩ := exists_algEquiv_fin_points R S E
  rw [← Nat.card_congr P, ← Module.finrank_baseChange (R := E), e.toLinearEquiv.finrank_eq]
  simp
end GlobalTheory
