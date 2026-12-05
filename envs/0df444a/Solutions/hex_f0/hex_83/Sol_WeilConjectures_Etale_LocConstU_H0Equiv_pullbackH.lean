-- Prove2me | solution 1 for WeilConjectures.Etale.LocConstU.H0Equiv_pullbackH
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:26.221179+00:00
-- url     : https://prove2.me/submissions/e7111ad2-d8a1-417b-bfb9-57f158dc50d8

import Mathlib
import Definitions.hex_68.hex_79.Def_WeilConjectures_Etale_H0Pullback
import Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.LocConstU.H0Equiv_pullbackH`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.LocConstU

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (A : Ab.{1})

theorem phiLC_LCpull :
    phiLC A ≫ LCpull g A = betaConst g A ≫ (smallEtalePushforward g).map (phiLC A) := by
  apply ((constAdj Y).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  rw [← cancel_mono ((smallEtalePushforwardTerminalSectionsIso g).hom.app (LC A))]
  rw [Category.assoc, Category.assoc]
  erw [(smallEtalePushforwardTerminalSectionsIso g).hom.naturality (phiLC A)]
  conv_rhs => rw [← Category.assoc]
  erw [betaConst_unit]
  rw [← Adjunction.homEquiv_unit]
  ext k
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [constAdj_homEquiv_apply, constAdj_homEquiv_apply, tsIso_app]
  have h1 : ∀ (X : Scheme.{0}) (U : (SmallEtaleSite X)ᵒᵖ) (k : A),
      (phiLC (X := X) A).hom.app U ((toSheafify (smallEtaleSiteTopology X)
        ((Functor.const _).obj A)).app U k) = (psiLC (X := X) A).app U k :=
    fun X U k ↦ ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app U) (toSheafify_phiLC A)) k
  erw [h1, h1]
  rfl

/-- $H^0$ of a constant sheaf is locally constant functions, compatibly with pullback -/
theorem _root_.solution (x : SmallEtaleCohomology Y (const Y A) 0) :
    H0Equiv Y' A (pullbackH g A 0 x) = (H0Equiv Y A x).comap g.base.hom := by
  have hterm : IsTerminal ((smallEtaleBaseChange g).obj (termObj Y)) :=
    (termIsTerminal Y).isTerminalObj (smallEtaleBaseChange g) _
  set u := hterm.from (termObj Y')
  simp only [H0Equiv, AddEquiv.trans_apply]
  rw [pullbackH_eq_coeff, WeilConjectures.Etale.equivZero_pullbackCoeff g (betaConst g A) (termIsTerminal Y)
    (termIsTerminal Y') u x]
  set s := Sheaf.H.equiv₀ _ (termIsTerminal Y) x
  have key : (phiLC (X := Y') A).hom.app (op ((smallEtaleBaseChange g).obj (termObj Y)))
      ((betaConst g A).hom.app (op (termObj Y)) s) =
      (LCpull g A).hom.app (op (termObj Y)) ((phiLC (X := Y) A).hom.app (op (termObj Y)) s) :=
    (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app (op (termObj Y)))
      (phiLC_LCpull g A)) s).symm
  have hu : u.left ≫ pullback.fst (termObj Y).hom g = g := by
    have h1 : u.left ≫ pullback.snd (termObj Y).hom g = 𝟙 Y' := MorphismProperty.Over.w u
    have h2 := pullback.condition (f := (termObj Y).hom) (g := g)
    erw [Category.comp_id] at h2
    rw [h2, ← Category.assoc, h1]
    erw [Category.id_comp]
  apply LocallyConstant.ext
  intro y
  erw [NatTrans.naturality_apply (phiLC (X := Y') A).hom u.op, key]
  let F : LocallyConstant Y A := (phiLC (X := Y) A).hom.app (op (termObj Y)) s
  change F ((pullback.fst (termObj Y).hom g) (u.left y)) = F (g y)
  exact congrArg (fun m : Y' ⟶ Y ↦ F (m y)) hu

end WeilConjectures.Etale.LocConstU
end

end
