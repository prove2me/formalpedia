-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:57.903508+00:00
-- url     : https://prove2.me/submissions/94cbd2b2-95bd-4aab-a0ba-4b7a1b6a38f6

import Mathlib
import Theorems.hex_78.hex_50.Thm_WeilConjectures_Etale_lerayDominatedNatIso_restrict
import Theorems.hex_20.hex_a9.Thm_WeilConjectures_Etale_lerayIndependentNatIso_restrict
import Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_viaGraph
import Theorems.hex_01.hex_94.Thm_WeilConjectures_Etale_lerayThroughOpenIso_restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_restrict`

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
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem comp_restrict_abs {𝒟 𝒟' 𝒳 𝒴 𝒮 : Type*} [Category* 𝒟] [Category* 𝒟'] [Category* 𝒳] [Category* 𝒴]
    [Category* 𝒮] (F : 𝒟' ⥤ 𝒟) (E : 𝒟 ⥤ 𝒳) {Lj M₁ M₂ : 𝒳 ⥤ 𝒮} {Lv Li : 𝒳 ⥤ 𝒴} (B : 𝒴 ⥤ 𝒮)
    (d : E ⋙ M₁ ≅ E ⋙ Lj) (h : E ⋙ M₂ = E ⋙ M₁) (h' : (F ⋙ E) ⋙ M₂ = (F ⋙ E) ⋙ M₁)
    (t : E ⋙ M₂ ≅ E ⋙ Lv ⋙ B) (i : E ⋙ Lv ≅ E ⋙ Li) :
    (Functor.isoWhiskerLeft F d).symm ≪≫ (eqToIso h').symm ≪≫ Functor.isoWhiskerLeft F t ≪≫
        (Functor.associator (F ⋙ E) Lv B).symm ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft F i) B ≪≫
        Functor.associator (F ⋙ E) Li B =
      Functor.isoWhiskerLeft F (d.symm ≪≫ (eqToIso h).symm ≪≫ t ≪≫ (Functor.associator E Lv B).symm ≪≫
        Functor.isoWhiskerRight i B ≪≫ Functor.associator E Li B) := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp [eqToHom_app]

/-- The Leray composition isomorphism is compatible with reindexing the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D D' : Type*} [Category* D] [Category* D'] (F : D' ⥤ D)
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hFE : LerayLevelDiagram (F ⋙ E)) :
    lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (F ⋙ E) hFE =
      Functor.isoWhiskerLeft F (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE) := by
  rw [lerayProjectiveCompositionNatIso_eq_viaGraph, lerayProjectiveCompositionNatIso_eq_viaGraph]
  unfold lerayCompositionViaGraph lerayCompositionViaModel
  simp only [lerayDominatedNatIso_restrict _ _ _ _ _ _ F E hE hFE, lerayThroughOpenIso_restrict _ _ _ _ _ _ _ _ F E hE hFE,
    lerayIndependentNatIso_restrict _ _ _ _ _ _ _ _ F E hE hFE]
  exact comp_restrict_abs F E _ _ _ _ _ _

end WeilConjectures.Etale
end

end
