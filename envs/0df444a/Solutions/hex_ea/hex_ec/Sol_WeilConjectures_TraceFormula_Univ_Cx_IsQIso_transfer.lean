-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.Cx.IsQIso.transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:41.269539+00:00
-- url     : https://prove2.me/submissions/c2f679e7-48da-42a3-8991-ed1ba2fbd739

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.Cx.IsQIso.transfer`

Elementary (transport of quasi-isomorphisms along isomorphisms of complexes); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Transfer

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S]
  {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {C' : Cx.{u', w} S} {D' : Cx.{u', w'} S}
  {f : ∀ i, C.X i →ₗ[R] D.X i} {f' : ∀ i, C'.X i →ₗ[S] D'.X i}
  (eC : ∀ i, C.X i ≃+ C'.X i) (eD : ∀ i, D.X i ≃+ D'.X i)
  (hC : ∀ i x, eC (i + 1) (C.d i x) = C'.d i (eC i x))
  (hD : ∀ i y, eD (i + 1) (D.d i y) = D'.d i (eD i y))
  (hf : ∀ i x, eD i (f i x) = f' i (eC i x))
include hC hD hf

/-- **Transport of quasi-isomorphisms** along additive isomorphisms of complexes compatible with the differentials and
with the maps. -/
theorem _root_.solution (h : Cx.IsQIso C D f) : Cx.IsQIso C' D' f' where
  inj0 x' hx hfx := by
    obtain ⟨x, rfl⟩ := (eC 0).surjective x'
    have h1 : C.d 0 x = 0 := (eC 1).injective (by rw [hC, hx, map_zero])
    have h2 : f 0 x = 0 := (eD 0).injective (by rw [hf, hfx, map_zero])
    rw [h.inj0 x h1 h2, map_zero]
  surj0 y' hy := by
    obtain ⟨y, rfl⟩ := (eD 0).surjective y'
    have h1 : D.d 0 y = 0 := (eD 1).injective (by rw [hD, hy, map_zero])
    obtain ⟨x, hx, hxy⟩ := h.surj0 y h1
    exact ⟨eC 0 x, by rw [← hC, hx, map_zero], by rw [← hf, hxy]⟩
  inj i x' hx hfx := by
    obtain ⟨x, rfl⟩ := (eC (i + 1)).surjective x'
    have h1 : C.d (i + 1) x = 0 := (eC (i + 2)).injective (by rw [hC, hx, map_zero])
    obtain ⟨y', hy'⟩ := hfx
    obtain ⟨y, rfl⟩ := (eD i).surjective y'
    have h2 : f (i + 1) x ∈ LinearMap.range (D.d i) :=
      ⟨y, (eD (i + 1)).injective (by rw [hD, hy', hf])⟩
    obtain ⟨z, hz⟩ := h.inj i x h1 h2
    exact ⟨eC i z, by rw [← hC, hz]⟩
  surj i y' hy := by
    obtain ⟨y, rfl⟩ := (eD (i + 1)).surjective y'
    have h1 : D.d (i + 1) y = 0 := (eD (i + 2)).injective (by rw [hD, hy, map_zero])
    obtain ⟨x, hx, z, hz⟩ := h.surj i y h1
    refine ⟨eC (i + 1) x, by rw [← hC, hx, map_zero], eD i z, ?_⟩
    rw [← hf, ← map_sub, ← hz, hD]

end Transfer

end WeilConjectures.TraceFormula.Univ
