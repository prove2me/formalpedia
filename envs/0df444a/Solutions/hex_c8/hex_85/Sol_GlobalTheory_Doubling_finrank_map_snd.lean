-- Prove2me | solution 1 for GlobalTheory.Doubling.finrank_map_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:56:27.413796+00:00
-- url     : https://prove2.me/submissions/b22c0be4-2f12-44d1-85a5-d389a7129ecd

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}
namespace GlobalTheory.Doubling
theorem _root_.solution (Y : Submodule E ((Fin r → E) × (Fin r → E))) :
    Module.finrank E (Y.map (LinearMap.snd E _ _)) +
      Module.finrank E (Y.comap (LinearMap.inl E (Fin r → E) (Fin r → E))) = Module.finrank E Y := by
  set f := (LinearMap.snd E (Fin r → E) (Fin r → E)).domRestrict Y with hf
  set g : Y.comap (LinearMap.inl E (Fin r → E) (Fin r → E)) →ₗ[E] Y :=
    LinearMap.codRestrict Y ((LinearMap.inl E (Fin r → E) (Fin r → E)).comp (Submodule.subtype _))
      (fun w => w.2) with hg
  have hinj : Function.Injective g := by
    intro u w huw
    have h := congrArg (fun y : Y => (y : (Fin r → E) × (Fin r → E)).1) huw
    exact Subtype.ext h
  have hrange : LinearMap.range g = LinearMap.ker f := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hy
      have h1 : (y : (Fin r → E) × (Fin r → E)).2 = 0 := hy
      have hy' : (LinearMap.inl E (Fin r → E) (Fin r → E)) (y : (Fin r → E) × (Fin r → E)).1 =
          (y : (Fin r → E) × (Fin r → E)) := by
        exact Prod.ext rfl h1.symm
      refine ⟨⟨(y : (Fin r → E) × (Fin r → E)).1, ?_⟩, ?_⟩
      · rw [Submodule.mem_comap, hy']
        exact y.2
      · exact Subtype.ext hy'
  have key := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, ← hrange, LinearMap.finrank_range_of_inj hinj] at key
  exact key
end GlobalTheory.Doubling
