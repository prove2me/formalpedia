-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition.integralMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:17.847725+00:00
-- url     : https://prove2.me/submissions/50fe0ca4-4859-4029-a803-40eb7efcafab

import Mathlib
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors Classical
open Module UniqueFactorizationMonoid IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
theorem _root_.solution (R : Subring C) (a : 𝓞 E) (x : R) :
    integralMap E R (a ⊗ₜ[ℤ] x) = (a : E) ⊗ₜ[ℚ] (x : C) := by
  refine (Algebra.TensorProduct.productMap_apply_tmul _ _ a x).trans ?_
  change ((a : E) ⊗ₜ[ℚ] (1 : C)) * ((1 : E) ⊗ₜ[ℚ] (x : C)) = _
  simp
end GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
