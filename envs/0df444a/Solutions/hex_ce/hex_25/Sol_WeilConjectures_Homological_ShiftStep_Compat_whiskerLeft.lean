-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.whiskerLeft
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:30.54201+00:00
-- url     : https://prove2.me/submissions/60b1d7f9-d732-4151-b15f-c7b53c333eb7

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.whiskerLeft`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]

namespace ShiftStep

/-- Left whiskering preserves compatibility with steps -/
theorem _root_.solution {Λ : 𝒞 ⥤ 𝒟} {Ψ Ψ' : 𝒟 ⥤ ℰ} (σΛ : ShiftStep Λ) {σ : ShiftStep Ψ} {σ' : ShiftStep Ψ'} {τ : Ψ ⟶ Ψ'}
    (h : Compat σ σ' τ) : Compat (σΛ.comp σ) (σΛ.comp σ') (Functor.whiskerLeft Λ τ) := by
  intro K
  simp only [comp_app, Functor.whiskerLeft_app, Category.assoc]
  rw [← reassoc_of% (τ.naturality (σΛ.app K)), h (Λ.obj K)]

end ShiftStep

end WeilConjectures.Homological
end

end
