-- Prove2me | solution 1 for WeilConjectures.Homological.lerayThroughOpenNatIso_shiftCompatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:12.893971+00:00
-- url     : https://prove2.me/submissions/a5b956d2-f484-4629-8c02-2e2455fa6460

import Mathlib
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Theorems.hex_32.hex_4c.Thm_WeilConjectures_Homological_ShiftStep_Compat_app
import Theorems.hex_e9.hex_bb.Thm_WeilConjectures_Homological_ShiftStep_Compat_associator
import Theorems.hex_df.hex_89.Thm_WeilConjectures_Homological_ShiftStep_Compat_refl
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_ce.hex_25.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerLeft
import Theorems.hex_a2.hex_d8.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_map
import Theorems.hex_6f.hex_26.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_trans
import Theorems.hex_1b.hex_a8.Thm_WeilConjectures_Homological_derivedPushCompositionNatIso_shiftCompat
import Theorems.hex_41.hex_4e.Thm_WeilConjectures_Homological_lerayOpenExchangeNatIso_inv_shiftCompatAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayThroughOpenNatIso_shiftCompatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)
open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayCompNat

/-- The comparison through an open subset is compatible with the shift step at each object -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t]
    (s : T ⟶ Y) (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v] (q : Q ⟶ S) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (v ≫ t)))) (rfShift (smallEtalePushforward (b ≫ q)))) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek v))) (rfShift (smallEtalePushforward s))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q)))) (E.obj x)
      ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb k H v q
        (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb k H v q E hE).hom.app x) := by
  let Kx := E.obj x
  let σJ := ShiftStep.ofCommShift (pullPlus (shriek (v ≫ t)))
  let σb := rfShift (smallEtalePushforward b)
  let σq := rfShift (smallEtalePushforward q)
  let σL := (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek v))) (rfShift (smallEtalePushforward s)))
  let σG := ShiftStep.ofCommShift (pullPlus (shriek k))
  have r1 := (ShiftStep.Compat.whiskerLeft σJ (derivedPushCompositionNatIso_shiftCompat b q)).app Kx
  have r2 := (ShiftStep.Compat.symm (ShiftStep.Compat.associator σJ σb σq)).app Kx
  have r3 := (ShiftStep.Compat.refl ((σJ.comp σb).comp σq)).app Kx
  have r4 := ShiftStep.CompatAt.map σq
    ((lerayOpenExchangeNatIso_inv_shiftCompatAt t s b hb k H v E hE hE1 x).trans
      ((ShiftStep.Compat.refl (σL.comp σG)).app Kx))
  have r5 := (ShiftStep.Compat.refl ((σL.comp σG).comp σq)).app Kx
  have r6 := (ShiftStep.Compat.associator σL σG σq).app Kx
  exact (r1.trans r2).trans (r3.trans (r4.trans (r5.trans r6)))

end WeilConjectures.Homological
end

end
