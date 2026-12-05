-- Prove2me | solution 1 for WeilConjectures.Homological.openProperExchange_inv_compatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:50.879097+00:00
-- url     : https://prove2.me/submissions/dfc7483b-ac99-4cb3-a68b-8a77f0d04028

import Mathlib
import Theorems.hex_32.hex_4c.Thm_WeilConjectures_Homological_ShiftStep_Compat_app
import Theorems.hex_32.hex_f2.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_inv
import Theorems.hex_f9.hex_9e.Thm_WeilConjectures_Homological_openProperExchange_shiftCompat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.openProperExchange_inv_compatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)


set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

private theorem shd_inv_compatAt {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {τ : Φ ⟶ Ψ} (h : ShiftStep.Compat σ σ' τ) (K : 𝒞)
    (h0 : IsIso (τ.app K)) (h1 : IsIso (τ.app (K⟦(1 : ℤ)⟧))) :
    ShiftStep.CompatAt σ' σ K (inv (I := h1) (τ.app (K⟦(1 : ℤ)⟧))) (inv (I := h0) (τ.app K)) :=
  ShiftStep.CompatAt.inv (h.app K)

/-- The inverse open-proper exchange is compatible with the shift step at objects where it is invertible -/
theorem _root_.solution {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j] (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U))
    (h0 : IsIso ((WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))).app K))
    (h1 : IsIso ((WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))).app (K⟦(1 : ℤ)⟧))) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.id _) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek (j ≫ jP)))) (rfShift (smallEtalePushforward g)))) (ShiftStep.comp (ShiftStep.id _) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward r))) (ShiftStep.ofCommShift (pullPlus (shriek jV))))) K (inv (I := h1) ((WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))).app (K⟦(1 : ℤ)⟧))) (inv (I := h0) ((WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))).app K)) := by
  exact shd_inv_compatAt (openProperExchange_shiftCompat jP r g jV H j) K h0 h1

end WeilConjectures.Homological
end

end
