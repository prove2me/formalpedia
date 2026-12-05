-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Sp.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:11.508382+00:00
-- url     : https://prove2.me/submissions/76268bf6-0481-4c82-87d0-2f38d7a6a14d

import Mathlib
import Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Sp.exists_section`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (F : SmallEtaleAbelianSheaf S)

local notation "Φ" => Scheme.pointSmallEtale s

/-- A finite stalk is realized on an affine étale neighbourhood -/
theorem _root_.solution [Finite (ToType ((Φ).sheafFiber.obj F))] :
    ∃ (W : S.Etale) (_ : IsAffine W.left) (l : (Φ).fiber.obj W)
      (σ : (Φ).sheafFiber.obj F ⟶ F.obj.obj (op W)),
      ∀ m, (Φ).toPresheafFiber W l F.obj (σ m) = m := by
  classical
  have : Fintype (ToType ((Φ).sheafFiber.obj F)) := Fintype.ofFinite _
  obtain ⟨V, a, ha, hadd⟩ := exists_sections_add s F Finset.univ
  obtain ⟨W, ⟨b⟩⟩ := exists_affine_hom s V
  have hW : IsAffine W.1.1.left := W.2
  let σ : (Φ).sheafFiber.obj F ⟶ F.obj.obj (op W.1.1) :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun m ↦ F.obj.map b.1.op (a m)) fun m n ↦ by
      have h := hadd (m, n) (Finset.mem_univ _)
      exact (congrArg (F.obj.map b.1.op) h).trans (map_add _ _ _))
  refine ⟨W.1.1, hW, W.1.2, σ, fun m ↦ ?_⟩
  exact (germ_map s F b (a m)).trans (ha m)

end WeilConjectures.HigherDirectImage.Sp
end

end
