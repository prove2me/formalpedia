-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.exists_locData
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:42.555354+00:00
-- url     : https://prove2.me/submissions/db96d4d1-0df3-41d0-a8cd-a0dbbacb436c

import Mathlib
import Definitions.hex_bf.hex_cb.Def_WeilConjectures_Etale_PreimmersionPointLiftHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.exists_locData`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- A constructible torsion sheaf is locally constant along specializations near a point -/
theorem _root_.solution {X : Scheme.{u}} {G : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) (x : X) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y →
      ∃ (W : Scheme.{u}) (q : W ⟶ X) (w₁ w₂ : W) (E : Ab.{u + 1})
        (_ : (smallEtalePullback q).obj G ≅ LocConstU.LC (X := W) E),
        Finite (ToType E) ∧ q w₁ = x ∧ q w₂ = y ∧ w₁ ⤳ w₂ ∧
        ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X), s default = y →
          ∃ l : Spec (.of Ω) ⟶ W, l ≫ q = s ∧ l default = w₂ := by
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.Opens := U₀
  obtain ⟨S, hS⟩ := hG ⟨U, hU⟩
  have hx₀ : (⟨x, hxU⟩ : U.toScheme) ∈ ⋃ i, Set.range (S.map i) := by
    rw [S.iUnion_range]
    trivial
  obtain ⟨i, x', hx'⟩ := Set.mem_iUnion.1 hx₀
  let t : S.stratum i ⟶ X := S.map i ≫ U.ι
  have htx : t x' = x := by
    change U.ι (S.map i x') = x
    rw [hx']
    rfl
  obtain ⟨P⟩ := hS i
  have hlc : IsLocallyClosed (Set.range t) := t.isLocallyClosed_range
  obtain ⟨O, Z, hO, hZ, hOZ⟩ := hlc
  have hxr : x ∈ Set.range t := ⟨x', htx⟩
  rw [hOZ] at hxr
  refine ⟨O, hO, hxr.1, fun y hyO hxy ↦ ?_⟩
  have hyr : y ∈ Set.range t := by
    rw [hOZ]
    exact ⟨hyO, hxy.mem_closed hZ hxr.2⟩
  obtain ⟨y', rfl⟩ := hyr
  have hxy' : x' ⤳ y' := by
    rw [← t.isEmbedding.isInducing.specializes_iff, htx]
    exact hxy
  obtain ⟨j, w, hw⟩ := P.cover.exists_eq y'
  let f := P.cover.f j
  have hf : Etale f := P.cover.map_prop j
  obtain ⟨w₁, hw₁, hfw₁⟩ := Flat.generalizingMap f (hw ▸ hxy')
  let e : (smallEtalePullback (f ≫ t)).obj G ≅ LocConstU.LC (X := P.cover.X j) (P.coefficient j) :=
    (smallEtalePullbackComp f t).app G ≪≫
      (smallEtalePullback f).mapIso ((smallEtalePullbackComp (S.map i) U.ι).app G) ≪≫
      P.pullbackIso j ≪≫ LocConstU.constIsoLC _
  refine ⟨P.cover.X j, f ≫ t, w₁, w, P.coefficient j, e, P.coefficient_finite j, ?_, ?_, hw₁, ?_⟩
  · change t (f w₁) = x
    rw [hfw₁, htx]
  · change t (f w) = t y'
    rw [hw]
  · intro Ω _ _ s hs
    obtain ⟨s', hs', hs'pt⟩ := exists_lift_of_isPreimmersion t s y' hs.symm
    obtain ⟨l, hl, hlpt⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f s' w (by rw [hw, hs'pt])
    exact ⟨l, by rw [← Category.assoc, hl, hs'], hlpt⟩

end WeilConjectures.Etale.Embed
end

end
