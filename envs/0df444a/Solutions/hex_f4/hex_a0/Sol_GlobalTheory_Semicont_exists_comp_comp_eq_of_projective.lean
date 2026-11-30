-- Prove2me | solution 1 for GlobalTheory.Semicont.exists_comp_comp_eq_of_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:51.38625+00:00
-- url     : https://prove2.me/submissions/3ec9aafc-45ac-45eb-b181-56576a833283

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber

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
theorem _root_.solution (g : M₁ →ₗ[R] M₂) [Module.Projective R M₂]
    [Module.Projective R (M₂ ⧸ LinearMap.range g)] : ∃ s : M₂ →ₗ[R] M₁, g ∘ₗ s ∘ₗ g = g := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (LinearMap.range g).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  have ht' : ∀ y, (LinearMap.range g).mkQ (t y) = y := fun y => LinearMap.congr_fun ht y
  let r : M₂ →ₗ[R] LinearMap.range g :=
    (LinearMap.id - t ∘ₗ (LinearMap.range g).mkQ).codRestrict _ fun x => by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, ht',
        sub_self]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict r g.surjective_rangeRestrict
  refine ⟨s, LinearMap.ext fun x => ?_⟩
  have h0 : (LinearMap.range g).mkQ (g x) = 0 := by simp
  have := congrArg Subtype.val (LinearMap.congr_fun hs (g x))
  simpa [r, h0] using this
end GlobalTheory.Semicont
