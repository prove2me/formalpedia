-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.Cx.isQIso_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:21.590928+00:00
-- url     : https://prove2.me/submissions/6dd78565-89d0-44a2-8798-bba8d3c9f798

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.Cx.isQIso_of_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

attribute [instance] Cx.acg Cx.mod

namespace Cx

section Chain

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S] {T : Type u''} [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {κ : R →+* T} [RingHomCompTriple σ τ κ]
  {C : Cx.{u, v} R} {D : Cx.{u', v'} S} {E : Cx.{u'', v''} T}

variable {f g : ∀ i, C.X i →ₛₗ[σ] D.X i}

end Chain

section QIso

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {E : Cx.{u, v''} R}

variable {f : ∀ i, C.X i →ₗ[R] D.X i}

/-- A chain map bijective on homology is a quasi-isomorphism -/
theorem _root_.solution (hf : IsChain C D f) (hb : ∀ i, Function.Bijective (Hmap hf i)) :
    IsQIso C D f where
  inj0 x hx hfx := by
    have h := (hb 0).1 (a₁ := C.cls ⟨x, hx⟩) (a₂ := 0) (by
      rw [map_zero, Hmap_cls, D.cls_eq_zero_iff, cycMap_coe]
      rw [D.bd_zero, Submodule.mem_bot]
      exact hfx)
    rw [C.cls_eq_zero_iff, C.bd_zero, Submodule.mem_bot] at h
    exact h
  surj0 y hy := by
    obtain ⟨x, hx⟩ := (hb 0).2 (D.cls ⟨y, hy⟩)
    obtain ⟨z, rfl⟩ := C.cls_surjective 0 x
    rw [Hmap_cls, D.cls_eq_cls_iff, cycMap_coe, D.bd_zero, Submodule.mem_bot, sub_eq_zero] at hx
    exact ⟨z, z.2, hx⟩
  inj i x hx hfx := by
    have h := (hb (i + 1)).1 (a₁ := C.cls ⟨x, hx⟩) (a₂ := 0) (by
      rw [map_zero, Hmap_cls, D.cls_eq_zero_iff, cycMap_coe]
      exact hfx)
    rw [C.cls_eq_zero_iff] at h
    exact h
  surj i y hy := by
    obtain ⟨x, hx⟩ := (hb (i + 1)).2 (D.cls ⟨y, hy⟩)
    obtain ⟨z, rfl⟩ := C.cls_surjective (i + 1) x
    rw [Hmap_cls, D.cls_eq_cls_iff, cycMap_coe] at hx
    exact ⟨z, z.2, hx⟩

variable {L : Cx.{u, v''} R} {w : ∀ i, D.X i →ₗ[R] L.X i}

end QIso

end Cx

end WeilConjectures.TraceFormula.Model
end

end
