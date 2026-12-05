-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.bijective_unitTop_pushforward_LC_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:45.073219+00:00
-- url     : https://prove2.me/submissions/f0505355-6e52-4d21-8d62-a4fb15a99cbe

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.bijective_unitTop_pushforward_LC_of_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Push

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Ab.{u + 1})

/-- Global sections of a finite pushforward of locally constant functions from a cartesian square -/
theorem _root_.solution {X' Z' : Scheme.{u}}
    (π : X' ⟶ Spec (CommRingCat.of A)) [IsFinite π] {g' : Z' ⟶ X'}
    {f' : Z' ⟶ Spec (CommRingCat.of (A ⧸ I))} (h : IsPullback g' f' π (specMk I))
    (hg' : Function.Bijective (lcComap M g')) :
    Function.Bijective (unitTop I ((smallEtalePushforward π).obj (LocConstU.LC M))) := by
  let i := specMk I
  let G : SmallEtaleAbelianSheaf X' := LocConstU.LC M
  let tZ := (smallEtaleBaseChange i).obj (topEtale _)

  let Φ := fun x ↦ (lcRestrFlat g' M).hom.app
      (op ((smallEtaleBaseChange f').obj tZ))
      (((bcMap h).app G).hom.app (op tZ) x)
  have hΦ : Function.Bijective Φ :=
    (bijective_app_of_isIso _ _).comp (bijective_app_of_isIso _ _)

  let q := bcTauLeft h (topEtale (Spec (CommRingCat.of A))).hom ≫ pullback.fst _ _
  have hq : Φ ∘ unitTop I ((smallEtalePushforward π).obj G) = lcComap M q := by
    funext σ
    let tX := topEtale (Spec (CommRingCat.of A))
    let η' := ((smallEtalePullbackPushforwardAdjunction g').unit.app G).hom.app
      (op ((smallEtaleBaseChange π).obj tX))
    have h1 := bcMap_transpose_apply h G tX σ
    change (lcRestrFlat _ M).hom.app _ (((bcMap h).app G).hom.app (op tZ) (unitTop I _ σ)) = _
    erw [← h1]
    have hn := ConcreteCategory.congr_hom ((lcRestrFlat g' M).hom.naturality
      ((bcTau h).app tX).op) (η' σ)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
    erw [hn]
    have hr := congrArg (fun φ ↦ φ.hom.app (op ((smallEtaleBaseChange π).obj tX)) σ)
      (lcRestr_eq g' M)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at hr
    erw [← hr]
    rfl
  have hqb : Function.Bijective (lcComap M q) := by
    have : IsIso (topEtale (Spec (CommRingCat.of A))).hom :=
      show IsIso (𝟙 (Spec (CommRingCat.of A))) from inferInstance
    have : IsIso (pullback.snd (topEtale (Spec (CommRingCat.of A))).hom i) := inferInstance
    have hq' : q = pullback.snd _ _ ≫ g' ≫
        inv (pullback.snd (topEtale (Spec (CommRingCat.of A))).hom π) := by
      have e : q ≫ pullback.snd (topEtale (Spec (CommRingCat.of A))).hom π =
          pullback.snd _ _ ≫ g' := by
        simp only [q, Category.assoc]
        exact bcTauLeft_fst_snd h _
      calc q = (q ≫ pullback.snd (topEtale (Spec (CommRingCat.of A))).hom π) ≫
            inv (pullback.snd (topEtale (Spec (CommRingCat.of A))).hom π) := by
            rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        _ = _ := by rw [e, Category.assoc]
    rw [hq']
    exact bijective_lcComap_comp M (bijective_lcComap_of_isIso M _)
      (bijective_lcComap_comp M hg' (bijective_lcComap_of_isIso M _))
  rw [← Function.Bijective.of_comp_iff' hΦ, hq]
  exact hqb

end Push

end WeilConjectures.Etale.HenselPair
end

end
