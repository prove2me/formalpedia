-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_natural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:50.345285+00:00
-- url     : https://prove2.me/submissions/1689c93d-23ff-4c0d-8be7-266abb430c13

import Mathlib
import Theorems.hex_20.hex_a9.Thm_WeilConjectures_Etale_lerayIndependentNatIso_restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_natural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Naturality of the model-independence isomorphism in the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type*} [Category* D] (E E' : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram E') (φ : E ⟶ E') :
    Functor.whiskerRight φ (lerayShriekAb j p) ≫ (lerayIndependentNatIso w j p k q hp hq h E' hE').hom =
      (lerayIndependentNatIso w j p k q hp hq h E hE).hom ≫ Functor.whiskerRight φ (lerayShriekAb k q) := by
  let Lev : ObjectProperty (DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :=
    fun L ↦ LerayLevelDiagram ((Functor.const (Discrete PUnit.{1})).obj L)
  have hι : LerayLevelDiagram Lev.ι := fun x ↦ x.property ⟨⟨⟩⟩
  have e₁ : lerayIndependentNatIso w j p k q hp hq h E hE =
      Functor.isoWhiskerLeft (Lev.lift E fun x _ ↦ hE x) (lerayIndependentNatIso w j p k q hp hq h Lev.ι hι) :=
    lerayIndependentNatIso_restrict w j p k q hp hq h (Lev.lift E fun x _ ↦ hE x) Lev.ι hι hE
  have e₂ : lerayIndependentNatIso w j p k q hp hq h E' hE' =
      Functor.isoWhiskerLeft (Lev.lift E' fun x _ ↦ hE' x) (lerayIndependentNatIso w j p k q hp hq h Lev.ι hι) :=
    lerayIndependentNatIso_restrict w j p k q hp hq h (Lev.lift E' fun x _ ↦ hE' x) Lev.ι hι hE'
  rw [e₁, e₂]
  apply NatTrans.ext
  funext x
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  have nat := (lerayIndependentNatIso w j p k q hp hq h Lev.ι hι).hom.naturality
    (Lev.fullyFaithfulι.preimage (X := (Lev.lift E fun x _ ↦ hE x).obj x)
      (Y := (Lev.lift E' fun x _ ↦ hE' x).obj x) (φ.app x))
  rw [Functor.comp_map, Functor.comp_map, Lev.fullyFaithfulι.map_preimage] at nat
  exact nat

end WeilConjectures.Etale
end

end
