-- Prove2me | solution 1 for WeilConjectures.Homological.openProperExchange_shiftCompat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:24:01.24393+00:00
-- url     : https://prove2.me/submissions/66e55c8d-5fdc-4c95-8d78-f9c63f45facc

import Mathlib
import Definitions.hex_6f.hex_35.Def_WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange
import Theorems.hex_e9.hex_bb.Thm_WeilConjectures_Homological_ShiftStep_Compat_associator
import Theorems.hex_b2.hex_92.Thm_WeilConjectures_Homological_ShiftStep_Compat_of_natTransCommShift
import Theorems.hex_74.hex_55.Thm_WeilConjectures_Homological_ShiftStep_Compat_rightUnitor
import Theorems.hex_e1.hex_6f.Thm_WeilConjectures_Homological_ShiftStep_Compat_symm
import Theorems.hex_f2.hex_9d.Thm_WeilConjectures_Homological_ShiftStep_Compat_trans
import Theorems.hex_ce.hex_25.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerLeft
import Theorems.hex_0a.hex_02.Thm_WeilConjectures_Homological_ShiftStep_Compat_whiskerRight
import Theorems.hex_60.hex_21.Thm_WeilConjectures_Homological_ShiftStep_id_app
import Theorems.hex_70.hex_66.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_app
import Theorems.hex_7e.hex_70.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_comp
import Theorems.hex_bd.hex_3b.Thm_WeilConjectures_Homological_lerayOpenRestrict_shiftCompat
import Theorems.hex_4e.hex_44.Thm_WeilConjectures_Homological_openShriekAdjunction_commShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.openProperExchange_shiftCompat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

private theorem shd_ofCommShift_id (𝒞 : Type*) [Category* 𝒞] [HasShift 𝒞 ℤ] :
    ShiftStep.ofCommShift (𝟭 𝒞) = ShiftStep.id 𝒞 := by
  ext K
  rw [ShiftStep.ofCommShift_app, ShiftStep.id_app]
  simp [Functor.commShiftIso_id_hom_app]

/-- The open-proper exchange is compatible with the shift step -/
theorem _root_.solution {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j] :
    ShiftStep.Compat (ShiftStep.comp (ShiftStep.id _) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward r))) (ShiftStep.ofCommShift (pullPlus (shriek jV))))) (ShiftStep.comp (ShiftStep.id _) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP)))) (rfShift (smallEtalePushforward g))))
      (WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))) := by
  have h5 := lerayOpenRestrict_shiftCompat jP r g jV H j
  have := openShriekAdjunction_commShift jV
  let σL := ShiftStep.ofCommShift (pullPlus (shriek jV))
  let σR := ShiftStep.ofCommShift (pullPlus (restr jV))
  let σB := (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP)))) (rfShift (smallEtalePushforward g)))
  have hcu : ShiftStep.Compat (σR.comp σL) (ShiftStep.id _)
      (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction jV).counit := by
    simp only [σR, σL]
    rw [← shd_ofCommShift_id, ← ShiftStep.ofCommShift_comp]
    exact ShiftStep.Compat.of_natTransCommShift _
  unfold WeilConjectures.Etale.OpenProperExchange.openProperExchange
    WeilConjectures.Etale.OpenProperExchange.adjunctionExchange
  exact (ShiftStep.Compat.whiskerLeft (ShiftStep.id _)
      ((ShiftStep.Compat.whiskerRight σL (ShiftStep.Compat.symm h5)).trans
        (ShiftStep.Compat.associator σB σR σL))).trans
    ((ShiftStep.Compat.symm (ShiftStep.Compat.associator (ShiftStep.id _) σB (σR.comp σL))).trans
      ((ShiftStep.Compat.whiskerLeft ((ShiftStep.id _).comp σB) hcu).trans
        (ShiftStep.Compat.rightUnitor _)))

end WeilConjectures.Homological
end

end
