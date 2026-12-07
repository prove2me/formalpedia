-- Prove2me | solution 2 for GlobalTheory.CmIdealGlue.natCast_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:49.032542+00:00
-- url     : https://prove2.me/submissions/87930d38-eb79-4eb2-b7b6-40c35cca48ca

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]
theorem solution (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ((n : ℤ_[ℓ] ⊗[ℤ] Λ)) = (n : ℤ_[ℓ]) ⊗ₜ[ℤ] (1 : Λ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
