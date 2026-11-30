-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:00:11.330868+00:00
-- url     : https://prove2.me/submissions/93d7bf8b-8e91-457a-836f-1c5900c167a8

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
namespace GlobalTheory.CmIdealGlue
theorem _root_.solution (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hn : ¬ ℓ ∣ n) :
    IsUnit (n : ℤ_[ℓ] ⊗[ℤ] Λ) := by
  have h : IsUnit (n : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hn))
  simpa using h.map (Algebra.TensorProduct.includeLeftRingHom : ℤ_[ℓ] →+* ℤ_[ℓ] ⊗[ℤ] Λ)
end GlobalTheory.CmIdealGlue
