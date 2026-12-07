-- Prove2me | solution 1 for WeilConjectures.Homological.lerayDominatedNatIso_shiftCompatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:11.802249+00:00
-- url     : https://prove2.me/submissions/b5bc9ce2-b108-4e13-a672-c03030320f02

import Mathlib
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
import Theorems.hex_32.hex_4c.Thm_WeilConjectures_Homological_ShiftStep_Compat_app
import Theorems.hex_e9.hex_bb.Thm_WeilConjectures_Homological_ShiftStep_Compat_associator
import Theorems.hex_df.hex_89.Thm_WeilConjectures_Homological_ShiftStep_Compat_refl
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_ce.hex_25.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerLeft
import Theorems.hex_a2.hex_d8.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_map
import Theorems.hex_6f.hex_26.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_trans
import Theorems.hex_1b.hex_a8.Thm_WeilConjectures_Homological_derivedPushCompositionNatIso_shiftCompat
import Theorems.hex_cc.hex_98.Thm_WeilConjectures_Homological_dominatedInnerIso_shiftCompatAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayDominatedNatIso_shiftCompatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.sq1bDefShriekLimits

set_option backward.isDefEq.respectTransparency.types false in

theorem lerayDominatedNatIso_eq {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a : T ⟶ P) [IsProper a]
    (ha : LocallyProjective K a) (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j p a ha u H E hE =
      Functor.isoWhiskerLeft E (Functor.isoWhiskerLeft (pullPlus (shriek u))
          (derivedPushCompositionNatIso a p) ≪≫
        (Functor.associator (pullPlus (shriek u)) (derivedPush a) (derivedPush p)).symm) ≪≫
      (Functor.associator E (lerayShriekAb u a) (derivedPush p)).symm ≪≫
      Functor.isoWhiskerRight (dominatedInnerIso j a ha u H E hE) (derivedPush p) ≪≫
      Functor.associator E (pullPlus (shriek j)) (derivedPush p) :=
  rfl

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

/-- The dominated comparison is compatible with the shift step at each object -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek u))) (rfShift (smallEtalePushforward (a ≫ p)))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (E.obj x)
      ((lerayDominatedNatIso j p a ha u H (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((lerayDominatedNatIso j p a ha u H E hE).hom.app x) := by
  let Kx := E.obj x
  let σU := ShiftStep.ofCommShift (pullPlus (shriek u))
  let σa := rfShift (smallEtalePushforward a)
  let σp := rfShift (smallEtalePushforward p)
  have q1 := (ShiftStep.Compat.whiskerLeft σU (derivedPushCompositionNatIso_shiftCompat a p)).app Kx
  have q2 := (ShiftStep.Compat.symm (ShiftStep.Compat.associator σU σa σp)).app Kx
  have q3 := (ShiftStep.Compat.refl ((σU.comp σa).comp σp)).app Kx
  have q4 := ShiftStep.CompatAt.map σp (dominatedInnerIso_shiftCompatAt j a ha u H E hE hE1 x)
  have q5 := (ShiftStep.Compat.refl ((ShiftStep.ofCommShift (pullPlus (shriek j))).comp σp)).app Kx
  rw [WeilConjectures.Etale.lerayDominatedNatIso_eq, WeilConjectures.Etale.lerayDominatedNatIso_eq]
  exact (q1.trans q2).trans (q3.trans (q4.trans q5))

end WeilConjectures.Homological
end

end
