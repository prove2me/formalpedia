-- Prove2me | solution 1 for WeilConjectures.Homological.lerayIndependentNatIso_shiftCompatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:52:13.284852+00:00
-- url     : https://prove2.me/submissions/b384a92f-420d-495a-b524-8604b0f616fe

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Theorems.hex_32.hex_f2.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_inv
import Theorems.hex_6f.hex_26.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_trans
import Theorems.hex_ca.hex_1e.Thm_WeilConjectures_Homological_lerayDominatedNatIso_shiftCompatAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayIndependentNatIso_shiftCompatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayIndependentNatIso LerayLevelDiagram lerayCompactificationGraph)
open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

private theorem shd9_compatAt_isoInv {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {K : 𝒞} {f1 : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)}
    {f0 : Φ.obj K ⟶ Ψ.obj K} (h : ShiftStep.CompatAt σ σ' K f1 f0)
    (e1 : Φ.obj (K⟦(1 : ℤ)⟧) ≅ Ψ.obj (K⟦(1 : ℤ)⟧)) (e0 : Φ.obj K ≅ Ψ.obj K) (hf1 : f1 = e1.hom := by rfl)
    (hf0 : f0 = e0.hom := by rfl) : ShiftStep.CompatAt σ' σ K e1.inv e0.inv := by
  subst hf1 hf0
  have := ShiftStep.CompatAt.inv h
  simpa using this

private theorem shd9_eqv {X T S : Scheme.{0}} (u : X ⟶ T) [IsOpenImmersion u] {p₁ p₂ : T ⟶ S} (hb : p₁ = p₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (x : D)
    (h1 : (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb u p₁ = (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb u p₂)
    (h0 : E ⋙ lerayShriekAb u p₁ = E ⋙ lerayShriekAb u p₂) :
    ShiftStep.CompatAt
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek u))) (rfShift (smallEtalePushforward p₁)))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek u))) (rfShift (smallEtalePushforward p₂)))
      (E.obj x) ((eqToIso h1).hom.app x) ((eqToIso h0).hom.app x) := by
  subst hb
  simp [ShiftStep.CompatAt]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem shd9_core {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}} {w : S ⟶ Spec (.of K)}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (G : WeilConjectures.PoincareDuality.TraceFK.LerayCompactificationGraph w j p k q (𝟙 X))
    (hR : IsPullback G.u (𝟙 X) G.b k) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D)
    (hG0 : E ⋙ lerayShriekAb G.u (G.a ≫ p) = E ⋙ lerayShriekAb G.u (G.b ≫ q))
    (hG1 : (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb G.u (G.a ≫ p) =
      (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb G.u (G.b ≫ q)) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))) (E.obj x)
      ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).inv.app x ≫ (eqToIso hG1).hom.app x ≫
        (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).inv.app x ≫ (eqToIso hG0).hom.app x ≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR E hE).hom.app x) := by
  have pa := lerayDominatedNatIso_shiftCompatAt j p G.a G.leftProjective G.u G.leftSquare E hE hE1 x
  have pb := lerayDominatedNatIso_shiftCompatAt k q G.b G.rightProjective G.u hR E hE hE1 x
  have pai := shd9_compatAt_isoInv pa ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).app x) ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).app x)
  have pe := shd9_eqv G.u G.overBase E x hG1 hG0
  exact pai.trans (pe.trans pb)

private theorem shd9_core2 {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}} {w : S ⟶ Spec (.of K)}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (G : WeilConjectures.PoincareDuality.TraceFK.LerayCompactificationGraph w j p k q (𝟙 X))
    (hR : IsPullback G.u (𝟙 X) G.b k) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D)
    (hG0 : E ⋙ lerayShriekAb G.u (G.a ≫ p) = E ⋙ lerayShriekAb G.u (G.b ≫ q))
    (hG1 : (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb G.u (G.a ≫ p) =
      (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb G.u (G.b ≫ q)) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))) (E.obj x)
      (((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).symm ≪≫ eqToIso hG1 ≪≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1)).hom.app x)
      (((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).symm ≪≫ eqToIso hG0 ≪≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR E hE)).hom.app x) := by
  have hc1 : ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).symm ≪≫ eqToIso hG1 ≪≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1)).hom.app x =
      (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).inv.app x ≫ (eqToIso hG1).hom.app x ≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR
          (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x := rfl
  have hc0 : ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).symm ≪≫ eqToIso hG0 ≪≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR E hE)).hom.app x =
      (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).inv.app x ≫ (eqToIso hG0).hom.app x ≫ (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q G.b G.rightProjective G.u hR E hE).hom.app x := rfl
  rw [hc1, hc0]
  exact shd9_core j p k q G hR E hE hE1 x hG0 hG1

private theorem shd9_eq_def {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    (h' : j ≫ p = ((𝟙 X) ≫ k) ≫ q) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hG : E ⋙ lerayShriekAb (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').u
        ((lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').a ≫ p) =
      E ⋙ lerayShriekAb (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').u
        ((lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').b ≫ q)) :
    lerayIndependentNatIso w j p k q hp hq h E hE =
      (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').a
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').leftProjective
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').u
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').leftSquare E hE).symm ≪≫ eqToIso hG ≪≫
      WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso k q
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').b
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').rightProjective
        (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').u
        (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h') E hE :=
  rfl

/-- The change-of-model isomorphism is compatible with the shift step at each object -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))) (E.obj x)
      ((lerayIndependentNatIso w j p k q hp hq h (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((lerayIndependentNatIso w j p k q hp hq h E hE).hom.app x) := by
  have h' : j ≫ p = ((𝟙 X) ≫ k) ≫ q := by simpa only [Category.id_comp] using h
  rw [shd9_eq_def w j p k q hp hq h h' E hE (by rw [(lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').overBase]),
    shd9_eq_def w j p k q hp hq h h' (E ⋙ shiftFunctor _ (1 : ℤ)) hE1
      (by rw [(lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').overBase])]
  exact shd9_core2 j p k q (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h')
    (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h') E hE hE1 x _ _

end WeilConjectures.Homological
end

end
