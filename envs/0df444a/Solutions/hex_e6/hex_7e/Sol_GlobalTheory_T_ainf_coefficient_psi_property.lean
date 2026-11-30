-- Prove2me | solution 1 for GlobalTheory.T.ainf_coefficient_psi_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:49.450806+00:00
-- url     : https://prove2.me/submissions/604076aa-1cf7-43d9-933d-527a8b35346f

import Mathlib
import Definitions.hex_80.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiProperty
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfCoefficientPsiPropertyStatement
import Theorems.hex_c6.hex_1c.Thm_GlobalTheory_LemYR_lemY_tensor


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ m : Ainf p O, m.coeff 0 ≠ 0 → ∀ z w : RL p O Λ, z * ψ (inA m) = inA m * w * ψ z → (inA m : RL p O Λ) ∣ z := by
  first | exact @GlobalTheory.LemYR.lemY_tensor | exact GlobalTheory.LemYR.lemY_tensor | (intros; apply GlobalTheory.LemYR.lemY_tensor <;> assumption)
end _root_.GlobalTheory.T
