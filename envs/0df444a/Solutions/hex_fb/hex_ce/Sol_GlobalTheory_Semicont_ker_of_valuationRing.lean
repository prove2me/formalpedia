-- Prove2me | solution 1 for GlobalTheory.Semicont.ker_of_valuationRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:18.852486+00:00
-- url     : https://prove2.me/submissions/15e6f19a-face-4099-b9d1-a5ae9c9cf753

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_58.hex_67.Thm_GlobalTheory_Semicont_exists_retraction_ker_of_projective
import Theorems.hex_d5.hex_04.Thm_GlobalTheory_Semicont_tensorKer_injective_of_retraction
import Theorems.hex_78.hex_11.Thm_GlobalTheory_Semicont_free_of_finite_of_isTorsionFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {M₀ M₁ : Type*}
  [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
namespace GlobalTheory.Semicont
theorem _root_.solution [Module.Finite R M₀] [Module.IsTorsionFree R M₀]
    [Module.IsTorsionFree R M₁] (d : M₀ →ₗ[R] M₁) :
    Module.Free R (LinearMap.range d) ∧
    Module.Finite R (LinearMap.ker d) ∧ Module.Free R (LinearMap.ker d) ∧
    (∃ N : Submodule R M₀, IsCompl (LinearMap.ker d) N) ∧
    ∀ (S N : Type*) [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N] [Module S N]
      [IsScalarTower R S N], Injective (LinearMap.tensorKer S N d) ∧
        (Module.Flat R N → Bijective (LinearMap.tensorKer S N d)) := by
  have h1 := free_of_finite_of_isTorsionFree R (LinearMap.range d)
  obtain ⟨r, hr⟩ := exists_retraction_ker_of_projective d
  have h2 : Module.Finite R (LinearMap.ker d) := Module.Finite.of_surjective r
    (RightInverse.surjective (g := (LinearMap.ker d).subtype) (LinearMap.congr_fun hr))
  exact ⟨h1, h2, free_of_finite_of_isTorsionFree R _,
    ⟨_, LinearMap.isCompl_of_proj (LinearMap.congr_fun hr)⟩,
    fun S N _ _ _ _ _ _ => ⟨tensorKer_injective_of_retraction S N d r hr,
      fun _ => (LinearMap.tensorKerEquiv S N d).bijective⟩⟩
end GlobalTheory.Semicont
