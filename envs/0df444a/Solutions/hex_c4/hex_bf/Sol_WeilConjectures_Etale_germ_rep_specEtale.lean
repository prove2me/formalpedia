-- Prove2me | solution 1 for WeilConjectures.Etale.germ_rep_specEtale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:18.616396+00:00
-- url     : https://prove2.me/submissions/0347ff24-a917-461c-b24c-eb91a7cfba33

import Mathlib
import Theorems.hex_23.hex_6b.Thm_WeilConjectures_Etale_Embed_nonempty_specPres
import Theorems.hex_9c.hex_14.Thm_WeilConjectures_Etale_exists_germ_rep_higherDirectImage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.germ_rep_specEtale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.Etale.RStp

set_option backward.isDefEq.respectTransparency.types false in

theorem tp_core {S P : Scheme.{0}} (f : P ⟶ S) (q : ℕ) (G : SmallEtaleAbelianSheaf P) {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ S) {V : S.Etale} {Y : Scheme.{0}} (g : Y ⟶ S) [AlgebraicGeometry.Etale g]
    (e : V ≅ Scheme.Etale.mk g)
    (v : (Scheme.pointSmallEtale t).fiber.obj V) (m : Spec (.of Ω) ⟶ Y) (h : m ≫ g = t)
    (hm : (Over.homMk m h : (Scheme.pointSmallEtale t).fiber.obj (Scheme.Etale.mk g)) =
      (Scheme.pointSmallEtale t).fiber.map e.hom v)
    (x : ToType ((relHPre f q G).obj (op V)))
    (y : ToType ((Scheme.pointSmallEtale t).sheafFiber.obj ((higherDirectImage f q).obj G)))
    (hx : (Scheme.pointSmallEtale t).toPresheafFiber V v ((higherDirectImage f q).obj G).obj
      ((toHigherDirectImage f q G).app (op V) x) = y)
    (m₂ : Spec (.of Ω) ⟶ Y) (hm₂ : m = m₂)
    (x' : ToType ((relHPre f q G).obj (op (Scheme.Etale.mk g)))) (hx' : x' = (relHPre f q G).map e.inv.op x) :
    eqToHom (congrArg (fun m' : Spec (.of Ω) ⟶ S =>
        (Scheme.pointSmallEtale m').sheafFiber.obj ((higherDirectImage f q).obj G)) h)
      ((Scheme.pointSmallEtale (m ≫ g)).toPresheafFiber (Scheme.Etale.mk g) (Over.homMk m₂ (by rw [← hm₂]; rfl))
        ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app _ x')) = y := by
  subst hm₂
  subst hx'
  subst h
  change (Scheme.pointSmallEtale (m ≫ g)).toPresheafFiber (Scheme.Etale.mk g) (Over.homMk m rfl)
    ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app (op (Scheme.Etale.mk g))
      ((relHPre f q G).map e.inv.op x)) = y
  rw [hm]
  have hv : (Scheme.pointSmallEtale (m ≫ g)).fiber.map e.inv
      ((Scheme.pointSmallEtale (m ≫ g)).fiber.map e.hom v) = v := by
    rw [← FunctorToTypes.map_comp_apply, Iso.hom_inv_id, FunctorToTypes.map_id_apply]
  have hn := ConcreteCategory.congr_hom ((toHigherDirectImage f q G).naturality e.inv.op) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [hn, (Scheme.pointSmallEtale (m ≫ g)).toPresheafFiber_w_apply e.inv _ _ _, hv]
  exact hx

set_option backward.isDefEq.respectTransparency.types false in

theorem tp_body {A C : Type} [CommRing A] [CommRing C] {P : Scheme.{0}} (f : P ⟶ Spec (.of A)) (q : ℕ)
    (G : SmallEtaleAbelianSheaf P) {Ω : Type} [Field Ω] [IsSepClosed Ω] (ρ : A →+* Ω) (φ : A →+* C)
    [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ))] (ρ' : C →+* Ω)
    (hρ : (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ) =
      𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))
    {V : (Spec (.of A)).Etale} (e : V ≅ Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
    (v : (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).fiber.obj V)
    (hm : (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) hρ :
      (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).fiber.obj
        (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).fiber.map e.hom v)
    (x : ToType ((relHPre f q G).obj (op V)))
    (y : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
      ((higherDirectImage f q).obj G)))
    (hx : (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).toPresheafFiber V v
      ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app (op V) x) = y)
    (x' : ToType ((relHPre f q G).obj (op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))))))
    (hx' : x' = (relHPre f q G).map e.inv.op x) :
      eqToHom (congrArg (fun m : Spec (.of Ω) ⟶ Spec (.of A) =>
          (Scheme.pointSmallEtale m).sheafFiber.obj ((higherDirectImage f q).obj G)) hρ)
        ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
          (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
          ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app _ x')) = y := by
  convert tp_core f q G _ (Spec.map (CommRingCat.ofHom φ)) e v _ hρ hm x y hx _ rfl _ hx' using 4
  rfl

end WeilConjectures.Etale.RStp

open WeilConjectures.Etale.RStp in
set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- Germs of higher direct images over an affine base come from an étale algebra -/
theorem _root_.solution {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {P : Scheme.{0}} (f : P ⟶ Spec (.of A)) (q : ℕ) (G : SmallEtaleAbelianSheaf P)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (ρ : A →+* Ω)
    (y : ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))).sheafFiber.obj
      ((higherDirectImage f q).obj G))) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C) (φ : A →+* C)
      (_ : φ.comp (algebraMap K A) = algebraMap K C) (_ : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ)))
      (ρ' : C →+* Ω) (_ : ρ'.comp φ = ρ)
      (hρ : (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ) =
        𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))
      (x : ToType ((relHPre f q G).obj (op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))))),
      eqToHom (congrArg (fun m : Spec (.of Ω) ⟶ Spec (.of A) =>
          (Scheme.pointSmallEtale m).sheafFiber.obj ((higherDirectImage f q).obj G)) hρ)
        ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
          (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
          ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app _ x)) = y := by
  obtain ⟨V, hV, v, x, hx⟩ := WeilConjectures.Etale.exists_germ_rep_higherDirectImage f q G
    (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) y
  obtain ⟨pres⟩ := WeilConjectures.Etale.Embed.nonempty_specPres V
  letI iK : Algebra K pres.C := ((algebraMap A pres.C).comp (algebraMap K A)).toAlgebra
  haveI : IsScalarTower K A pres.C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI iF : Algebra.FiniteType K pres.C :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A pres.C)
  haveI hE : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap A pres.C))) :=
    WeilConjectures.Etale.Embed.etale_specAlg pres.C
  let Φ := Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ))
  let e : V ≅ Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap A pres.C))) := pres.iso
  obtain ⟨v', hv'⟩ : ∃ v' : Φ.fiber.obj (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap A pres.C)))),
      v' = Φ.fiber.map e.hom v := ⟨_, rfl⟩
  obtain ⟨ρ', hψ⟩ : ∃ ρ' : pres.C →+* Ω, Spec.map (CommRingCat.ofHom ρ') = v'.left :=
    ⟨(Spec.preimage v'.left).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have hw : v'.left ≫ Spec.map (CommRingCat.ofHom (algebraMap A pres.C)) =
      𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ) := Over.w v'
  have hρ : (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A pres.C)) = 𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ) := by
    rw [Category.id_comp, hψ]; exact hw
  have hρr : ρ'.comp (algebraMap A pres.C) = ρ := by
    have h1 : Spec.map (CommRingCat.ofHom (ρ'.comp (algebraMap A pres.C))) =
        Spec.map (CommRingCat.ofHom ρ) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ]
      exact hw.trans (Category.id_comp _)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have hm : (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) hρ :
      Φ.fiber.obj (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap A pres.C))))) =
        Φ.fiber.map e.hom v := by
    rw [← hv']
    apply Over.OverMorphism.ext
    change 𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ') = v'.left
    rw [Category.id_comp, hψ]
  refine ⟨pres.C, pres.ring, iK, iF, algebraMap A pres.C, rfl, hE, ρ', hρr, hρ,
    (relHPre f q G).map e.inv.op x, ?_⟩
  exact tp_body f q G ρ (algebraMap A pres.C) ρ' hρ e v hm x y hx _ rfl
end

end
