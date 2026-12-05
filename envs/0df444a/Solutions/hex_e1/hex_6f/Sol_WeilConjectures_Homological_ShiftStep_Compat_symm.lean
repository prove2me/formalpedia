-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.Compat.symm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:58.817156+00:00
-- url     : https://prove2.me/submissions/59eb6ae3-b906-4d80-8b46-a00662e44099

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.Compat.symm`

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

/-- The inverse of a compatible isomorphism is compatible -/
theorem _root_.solution {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {e : Φ ≅ Ψ} (h : Compat σ σ' e.hom) :
    Compat σ' σ e.inv := by
  intro K
  rw [← cancel_epi (e.hom.app (K⟦(1 : ℤ)⟧)), e.hom_inv_id_app_assoc, reassoc_of% (h K), ← Functor.map_comp,
    e.hom_inv_id_app]
  simp

end ShiftStep

end WeilConjectures.Homological
end

end
