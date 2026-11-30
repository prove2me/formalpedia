-- Prove2me | solution 1 for GlobalTheory.T.ainf_element_theta_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:25.986115+00:00
-- url     : https://prove2.me/submissions/d5c65664-6b98-48e6-af24-8351870dd5b4

import Mathlib
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatible
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatibleStatement
import Theorems.hex_78.hex_bd.Thm_GlobalTheory_DetInv_inA_mem_nonZeroDivisors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ a : Ainf p O, a ≠ 0 → (inA a : RL p O Λ) ∈ nonZeroDivisors (RL p O Λ) := by
  first | exact @GlobalTheory.DetInv.inA_mem_nonZeroDivisors | exact GlobalTheory.DetInv.inA_mem_nonZeroDivisors | (intros; apply GlobalTheory.DetInv.inA_mem_nonZeroDivisors <;> assumption)
end _root_.GlobalTheory.T
