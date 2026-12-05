-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.trans
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:59.854959+00:00
-- url     : https://prove2.me/submissions/d0de8b35-4056-413e-8860-779394521166

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.trans`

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

/-- Composites of compatible transformations are compatible -/
theorem _root_.solution {Φ Ψ Θ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {σ'' : ShiftStep Θ} {τ : Φ ⟶ Ψ} {τ' : Ψ ⟶ Θ}
    (h : Compat σ σ' τ) (h' : Compat σ' σ'' τ') : Compat σ σ'' (τ ≫ τ') := by
  intro K
  simp only [NatTrans.comp_app, Category.assoc, Functor.map_comp]
  rw [h' K, reassoc_of% (h K)]

end ShiftStep

end WeilConjectures.Homological
end

end
