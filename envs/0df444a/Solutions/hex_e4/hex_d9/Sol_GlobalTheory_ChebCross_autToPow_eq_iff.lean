-- Prove2me | solution 1 for GlobalTheory.ChebCross.autToPow_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:06:32.251027+00:00
-- url     : https://prove2.me/submissions/82f435b2-6be5-48b7-8978-02fb13233e0e

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_73.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicCrossingFieldDecidingFrobenius

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.ChebCross
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
namespace GlobalTheory.ChebCross
theorem _root_.solution {m : ℕ} [NeZero m] {ζ : Ω} (hζ : IsPrimitiveRoot ζ m) (f : Ω ≃ₐ[F] Ω)
    (j : (ZMod m)ˣ) : hζ.autToPow F f = j ↔ f ζ = ζ ^ (j : ZMod m).val := by
  constructor
  · rintro rfl
    exact (hζ.autToPow_spec F f).symm
  · intro h
    rw [← hζ.autToPow_spec F f] at h
    have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
    exact Units.ext (ZMod.val_injective m this)
end GlobalTheory.ChebCross
