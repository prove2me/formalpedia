-- Prove2me | solution 1 for WeilConjectures.Homological.dominatedInnerIso_shiftCompatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:23.466317+00:00
-- url     : https://prove2.me/submissions/7a094269-15ac-4274-9ca4-d153822ae7cc

import Mathlib
import Definitions.hex_5e.hex_37.Def_WeilConjectures_Etale_DominatedInnerIsoHeavy
import Theorems.hex_cd.hex_4c.Thm_WeilConjectures_Etale_OpenProperExchange_openProperExchange_eq_lerayOpenExchange
import Theorems.hex_32.hex_4c.Thm_WeilConjectures_Homological_ShiftStep_Compat_app
import Theorems.hex_df.hex_89.Thm_WeilConjectures_Homological_ShiftStep_Compat_refl
import Theorems.hex_a2.hex_d8.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_map
import Theorems.hex_6f.hex_26.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_trans
import Theorems.hex_63.hex_e3.Thm_WeilConjectures_Homological_ShiftStep_compatAt_eqToHom
import Theorems.hex_51.hex_60.Thm_WeilConjectures_Homological_ShiftStep_id_comp_eq
import Theorems.hex_8f.hex_ab.Thm_WeilConjectures_Homological_openProperExchange_app
import Theorems.hex_f2.hex_3b.Thm_WeilConjectures_Homological_openProperExchange_inv_compatAt
import Theorems.hex_b6.hex_da.Thm_WeilConjectures_Homological_shriekPushId_shiftCompat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.dominatedInnerIso_shiftCompatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

private theorem shd7_inv_eq {C : Type*} [Category* C] {A B : C} (f : A ⟶ B) (h : IsIso f) (e : A ≅ B)
    (hf : f = e.hom) : inv (I := h) f = e.inv := by
  subst hf
  exact IsIso.inv_eq_of_hom_inv_id e.hom_inv_id

private theorem shd7_compatAt_inv {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {K : 𝒞}
    {f1 : Ψ.obj (K⟦(1 : ℤ)⟧) ⟶ Φ.obj (K⟦(1 : ℤ)⟧)} {f0 : Ψ.obj K ⟶ Φ.obj K} (h1 : IsIso f1) (h0 : IsIso f0)
    (e1 : Ψ.obj (K⟦(1 : ℤ)⟧) ≅ Φ.obj (K⟦(1 : ℤ)⟧)) (e0 : Ψ.obj K ≅ Φ.obj K) (hf1 : f1 = e1.hom)
    (hf0 : f0 = e0.hom) (h : ShiftStep.CompatAt σ σ' K (inv (I := h1) f1) (inv (I := h0) f0)) :
    ShiftStep.CompatAt σ σ' K e1.inv e0.inv := by
  rw [shd7_inv_eq f1 h1 e1 hf1, shd7_inv_eq f0 h0 e0 hf0] at h
  exact h

/-- The inner isomorphism of the dominated comparison is compatible with the shift step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P T : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek u))) (rfShift (smallEtalePushforward a))) (ShiftStep.ofCommShift (pullPlus (shriek j))) (E.obj x)
      ((WeilConjectures.Etale.dominatedInnerIso j a ha u H (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((WeilConjectures.Etale.dominatedInnerIso j a ha u H E hE).hom.app x) := by
  let Kx := E.obj x
  let d := WeilConjectures.Etale.OpenProperExchange.openProperExchange u (𝟙 X) a j H (𝟙 X)
    (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf X)))
  let b := lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE
  let b1 := lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) (E ⋙ shiftFunctor _ (1 : ℤ)) hE1
  have e0 : d.app Kx = b.hom.app x :=
    (openProperExchange_app u (𝟙 X) a j H (𝟙 X) E x).symm.trans (congrArg (fun τ ↦ τ.app x)
      (WeilConjectures.Etale.OpenProperExchange.openProperExchange_eq_lerayOpenExchange u (𝟙 X) a ha j H (𝟙 X)
        E hE))
  have e1 : d.app (Kx⟦(1 : ℤ)⟧) = b1.hom.app x :=
    (openProperExchange_app u (𝟙 X) a j H (𝟙 X) (E ⋙ shiftFunctor _ (1 : ℤ)) x).symm.trans
      (congrArg (fun τ ↦ τ.app x)
        (WeilConjectures.Etale.OpenProperExchange.openProperExchange_eq_lerayOpenExchange u (𝟙 X) a ha j H
          (𝟙 X) (E ⋙ shiftFunctor _ (1 : ℤ)) hE1))
  have h0 : IsIso (d.app Kx) := by rw [e0]; infer_instance
  have h1 : IsIso (d.app (Kx⟦(1 : ℤ)⟧)) := by rw [e1]; infer_instance
  have p2 := shd7_compatAt_inv h1 h0 (b1.app x) (b.app x) e1 e0
    (openProperExchange_inv_compatAt u (𝟙 X) a j H (𝟙 X) Kx h0 h1)
  rw [ShiftStep.id_comp_eq, ShiftStep.id_comp_eq] at p2
  have p1 := ShiftStep.compatAt_eqToHom
    (fun v : {v : X ⟶ T // IsOpenImmersion v} ↦ haveI := v.2; lerayShriekAb v.1 a)
    (fun v ↦ haveI := v.2; ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek v.1)))
      (rfShift (smallEtalePushforward a)))
    (i := ⟨u, inferInstance⟩) (i' := ⟨𝟙 X ≫ u, inferInstance⟩) (Subtype.ext (Category.id_comp u).symm) E x
    (by simp only [Category.id_comp]) (by simp only [Category.id_comp])
  have p3 := (ShiftStep.Compat.refl
    (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (𝟙 X)))) (rfShift (smallEtalePushforward (𝟙 X)))) (ShiftStep.ofCommShift (pullPlus (shriek j))))).app Kx
  have p4 := ShiftStep.CompatAt.map (ShiftStep.ofCommShift (pullPlus (shriek j)))
    (((shriekPushId_shiftCompat X).app Kx).trans ((ShiftStep.Compat.refl (ShiftStep.id _)).app Kx))
  rw [ShiftStep.id_comp_eq] at p4
  exact p1.trans (p2.trans (p3.trans p4))

end WeilConjectures.Homological
end

end
