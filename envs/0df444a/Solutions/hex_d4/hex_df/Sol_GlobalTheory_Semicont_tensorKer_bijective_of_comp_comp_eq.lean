-- Prove2me | solution 1 for GlobalTheory.Semicont.tensorKer_bijective_of_comp_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:11:04.269558+00:00
-- url     : https://prove2.me/submissions/b698f760-adfa-4145-a52f-d7aba6b09ada

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_d5.hex_04.Thm_GlobalTheory_Semicont_tensorKer_injective_of_retraction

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
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
namespace GlobalTheory.Semicont
theorem _root_.solution (S N : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (g : M₁ →ₗ[R] M₂)
    (s : M₂ →ₗ[R] M₁) (hs : g ∘ₗ s ∘ₗ g = g) : Bijective (LinearMap.tensorKer S N g) := by
  have hs' : ∀ x, g (s (g x)) = g x := LinearMap.congr_fun hs
  let r : M₁ →ₗ[R] LinearMap.ker g :=
    (LinearMap.id - s ∘ₗ g).codRestrict _ fun x => by simp [hs']
  refine ⟨tensorKer_injective_of_retraction S N g r ?_, fun z => ⟨r.lTensor N z.1, ?_⟩⟩
  · ext x
    simp [r]
  · have hz : g.lTensor N z.1 = 0 := z.2
    ext
    rw [LinearMap.tensorKer_coe, ← LinearMap.lTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
      LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.lTensor_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, hz, map_zero, sub_zero, LinearMap.id_apply]
end GlobalTheory.Semicont
