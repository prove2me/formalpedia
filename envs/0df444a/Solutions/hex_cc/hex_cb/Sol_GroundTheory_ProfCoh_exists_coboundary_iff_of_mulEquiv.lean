-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_coboundary_iff_of_mulEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:16:44.464757+00:00
-- url     : https://prove2.me/submissions/6fa4de14-d591-4d58-8c8e-287017662986

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
namespace GroundTheory.ProfCoh
theorem _root_.solution {Γ Γ' X : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
    [TopologicalSpace Γ'] [AddCommGroup X] (e : Γ' ≃* Γ) (he : Continuous e) (he' : Continuous e.symm)
    (ρ : Γ → X → X) (ρ' : Γ' → X → X) (hρ : ∀ g x, ρ (e g) x = ρ' g x)
    (c : Γ → Γ → X) (c' : Γ' → Γ' → X) (hc : ∀ g h, c (e g) (e h) = c' g h) :
    (∃ f : Γ → X, IsLocallyConstant f ∧ ∀ g h, c g h = ρ g (f h) - f (g * h) + f g) ↔
      ∃ f : Γ' → X, IsLocallyConstant f ∧ ∀ g h, c' g h = ρ' g (f h) - f (g * h) + f g := by
  constructor
  · rintro ⟨f, hf, hfc⟩
    refine ⟨fun g => f (e g), hf.comp_continuous he, fun g h => ?_⟩
    show c' g h = ρ' g (f (e h)) - f (e (g * h)) + f (e g)
    rw [← hc, hfc, map_mul, hρ]
  · rintro ⟨f, hf, hfc⟩
    refine ⟨fun g => f (e.symm g), hf.comp_continuous he', fun g h => ?_⟩
    obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨h, rfl⟩ := e.surjective h
    show c (e g) (e h) = ρ (e g) (f (e.symm (e h))) - f (e.symm (e g * e h)) + f (e.symm (e g))
    rw [hc, hfc, ← map_mul, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, hρ]
end GroundTheory.ProfCoh
