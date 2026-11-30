-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.UProd.pure_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:35:54.561195+00:00
-- url     : https://prove2.me/submissions/4d2cbc68-1b99-4941-887b-d5c05097dd1d

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Theorems.hex_79.hex_a9.Thm_UpperTheory_V_AlgebraTools_ULim_mk_surjective
import Theorems.hex_0f.hex_13.Thm_UpperTheory_V_AlgebraTools_ULim_mk_eq_zero
import Theorems.hex_e6.hex_e9.Thm_UpperTheory_V_AlgebraTools_UProd_mk_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {ι R : Type} [CommRing R] (F : Filter ι) (I : ℕ → Ideal R)
  (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
namespace UpperTheory.V.AlgebraTools
namespace UProd
theorem _root_.solution (i₀ : ι) :
    ∃ e : UProd R (pure i₀) M →ₗ[R] M i₀, Function.Bijective e ∧ ∀ p, e (ULim.mk _ _ M p) = p i₀ := by
  refine ⟨Submodule.liftQ _ (LinearMap.proj i₀) fun p hp => ?_, ⟨?_, ?_⟩, fun _ => rfl⟩
  · simpa using hp 0
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := ULim.mk_surjective _ _ M x
    exact UProd.mk_eq_zero.2 hx
  · classical
    intro m
    exact ⟨ULim.mk _ _ M (Pi.single i₀ m), by
      show (Pi.single i₀ m : ∀ i, M i) i₀ = m
      simp⟩
end UProd
end UpperTheory.V.AlgebraTools
