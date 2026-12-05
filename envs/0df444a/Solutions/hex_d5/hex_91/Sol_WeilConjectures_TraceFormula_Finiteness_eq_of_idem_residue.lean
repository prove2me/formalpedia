-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.eq_of_idem_residue
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:51.052335+00:00
-- url     : https://prove2.me/submissions/efb266ff-480a-4df6-ae22-ff345598c318

import Mathlib
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.eq_of_idem_residue`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Idem

variable {Y : Scheme.{u}}

/-- Idempotents are determined by their residues -/
theorem _root_.solution {e₁ e₂ : Γ(Y, ⊤)} (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (h : ∀ y, resid y e₁ = resid y e₂) : e₁ = e₂ := by
  have r01 : ∀ y, resid y e₁ = 0 ∨ resid y e₁ = 1 := fun y ↦
    IsIdempotentElem.iff_eq_zero_or_one.1 (h₁.map (resid y))
  have k1 : e₁ * (1 - e₂) = 0 := by
    refine idem_eq_zero (h₁.mul (IsIdempotentElem.one_sub h₂)) fun y ↦ ?_
    rw [map_mul, map_sub, map_one, ← h y]
    rcases r01 y with h0 | h0 <;> rw [h0] <;> simp
  have k2 : e₂ * (1 - e₁) = 0 := by
    refine idem_eq_zero (h₂.mul (IsIdempotentElem.one_sub h₁)) fun y ↦ ?_
    rw [map_mul, map_sub, map_one, ← h y]
    rcases r01 y with h0 | h0 <;> rw [h0] <;> simp
  have a1 : e₁ = e₁ * e₂ := by rw [mul_sub, mul_one, sub_eq_zero] at k1; exact k1
  have a2 : e₂ = e₂ * e₁ := by rw [mul_sub, mul_one, sub_eq_zero] at k2; exact k2
  rw [a1, mul_comm, ← a2]

end Idem

section Cover

variable {R : Type u}
  [CommRing R]
  {M₀ : Type u}
  [AddCommGroup M₀]

end Cover

end WeilConjectures.TraceFormula.Finiteness
end

end
