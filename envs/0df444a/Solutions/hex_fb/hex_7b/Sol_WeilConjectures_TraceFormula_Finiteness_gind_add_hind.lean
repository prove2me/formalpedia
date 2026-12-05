-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.gind_add_hind
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:45:44.522581+00:00
-- url     : https://prove2.me/submissions/595c21c7-3993-45c6-86fe-2d622ceeb270

import Mathlib
import Definitions.hex_65.hex_4d.Def_WeilConjectures_Etale_TorsorDescentAlg
import Definitions.hex_55.hex_99.Def_WeilConjectures_TraceFormula_GroupTorsorDescentAlg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.gind_add_hind`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale.Torsor

universe u v

set_option linter.unusedSectionVars false

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

variable {R S}
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (E : GCocycle R S G)

variable {K : Type*} [Field K]

/-- A cocycle identity for the indices attached to descent along a finite group -/
theorem _root_.solution [Module.Flat R S] (ρa ρb : S ⊗[R] descG E →+* K) (σ : S ⊗[R] S →+* K)
    (hφ : ∀ c : descG E, ρa (1 ⊗ₜ c) = ρb (1 ⊗ₜ c))
    (hσ₁ : ∀ s : S, σ (s ⊗ₜ 1) = ρb (s ⊗ₜ 1)) (hσ₂ : ∀ s : S, σ (1 ⊗ₜ s) = ρa (s ⊗ₜ 1)) :
    gindG E σ + hindG E ρa = hindG E ρb := by
  apply hindG_unique
  intro c
  rw [← rho_one_tmulG, ← hφ, rho_one_tmulG, ← hσ₂, ← hσ₁]
  have hc := (mem_descG E).1 c.2 (hindG E ρa)
  rw [hc, map_sum]
  simp only [map_mul]
  have := (E.isOrth.map σ).sum_mul_eq (fun a ↦ σ (inl R S
    ((c : G → S) (a + hindG E ρa))))
  simp only [inl_apply] at this
  rw [this]
  rfl

end WeilConjectures.TraceFormula.Finiteness
end

end
