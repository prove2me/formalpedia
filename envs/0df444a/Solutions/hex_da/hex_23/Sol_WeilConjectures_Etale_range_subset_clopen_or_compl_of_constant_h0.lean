-- Prove2me | solution 1 for WeilConjectures.Etale.range_subset_clopen_or_compl_of_constant_h0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:42.091382+00:00
-- url     : https://prove2.me/submissions/b455bb02-3eaf-4f89-8c7f-5fbd75b63b80

import Mathlib
import Theorems.hex_f0.hex_83.Thm_WeilConjectures_Etale_LocConstU_H0Equiv_pullbackH

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.range_subset_clopen_or_compl_of_constant_h0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- If pulled-back $H^0$ is constant, the image lies on one side of each clopen -/
theorem _root_.solution
    {K : Type} [Field K] {V W : Scheme.{0}}
    (p : V ⟶ Spec (.of K)) (h : W ⟶ V) (A : Ab.{1}) [Nontrivial (ToType A)]
    (hc : ∀ x : SmallEtaleCohomology V (const V A) 0,
      ∃ y : SmallEtaleCohomology (Spec (.of K)) (const _ A) 0,
        pullbackH h A 0 x = pullbackH (h ≫ p) A 0 y)
    {U : Set V} (hU : IsClopen U) : Set.range h ⊆ U ∨ Set.range h ⊆ Uᶜ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne (ToType A)
  let bU := LocallyConstant.map (fun i : Fin 2 => if i = 0 then a else b)
    (LocallyConstant.ofIsClopen hU)
  let x := (LocConstU.H0Equiv V A).symm bU
  obtain ⟨y, hy⟩ := hc x
  have hb : bU.comap h.base.hom =
      (LocConstU.H0Equiv (Spec (.of K)) A y).comap (h ≫ p).base.hom := by
    have hx : LocConstU.H0Equiv V A x = bU := AddEquiv.apply_symm_apply _ _
    calc
      _ = (LocConstU.H0Equiv V A x).comap h.base.hom := by rw [hx]
      _ = LocConstU.H0Equiv W A (pullbackH h A 0 x) :=
        (LocConstU.H0Equiv_pullbackH h A x).symm
      _ = LocConstU.H0Equiv W A (pullbackH (h ≫ p) A 0 y) := congrArg _ hy
      _ = _ := LocConstU.H0Equiv_pullbackH (h ≫ p) A y
  have hb' (w z : W) : bU (h w) = bU (h z) := by
    have hpoint : (h ≫ p) w = (h ≫ p) z := Subsingleton.elim _ _
    have hw := congrArg (fun f : LocallyConstant W (ToType A) => f w) hb
    have hz := congrArg (fun f : LocallyConstant W (ToType A) => f z) hb
    change bU (h w) = LocConstU.H0Equiv (Spec (.of K)) A y ((h ≫ p) w) at hw
    change bU (h z) = LocConstU.H0Equiv (Spec (.of K)) A y ((h ≫ p) z) at hz
    exact hw.trans ((congrArg _ hpoint).trans hz.symm)
  by_cases hAll : Set.range h ⊆ U
  · exact Or.inl hAll
  · right
    obtain ⟨z, ⟨w, rfl⟩, hw⟩ := Set.not_subset.mp hAll
    rintro _ ⟨v, rfl⟩ hv
    have hv' : h v ∈ U := by simpa using hv
    have heq := hb' v w
    simp [bU, LocallyConstant.map_apply, LocallyConstant.ofIsClopen, hw, hv'] at heq
    exact hab heq

end WeilConjectures.Etale
end

end
