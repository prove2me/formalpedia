-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.associator
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:27.008122+00:00
-- url     : https://prove2.me/submissions/7f757972-44c0-4d1d-9154-5f8c38e80c0d

import Mathlib
import Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.associator`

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

/-- The associator is compatible with composite steps -/
theorem _root_.solution {Φ : 𝒞 ⥤ 𝒟} {Ψ : 𝒟 ⥤ ℰ} {Θ : ℰ ⥤ ℱ} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) (σ'' : ShiftStep Θ) :
    Compat ((σ.comp σ').comp σ'') (σ.comp (σ'.comp σ'')) (Functor.associator Φ Ψ Θ).hom := by
  intro K
  simp [comp_app]

end ShiftStep

end WeilConjectures.Homological
end

end
