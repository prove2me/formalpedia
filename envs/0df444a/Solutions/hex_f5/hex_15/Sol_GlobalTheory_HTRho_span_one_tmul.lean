-- Prove2me | solution 1 for GlobalTheory.HTRho.span_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:08:56.835579+00:00
-- url     : https://prove2.me/submissions/ed2c7ff3-36fa-46c5-9604-f59781736b17

import Mathlib
open TensorProduct
set_option autoImplicit false
theorem solution (k : Type) [Field k] (C O : Type) [CommRing C] [Ring O] [Algebra C O] [Algebra C k] :
    Submodule.span k (Set.range fun o : O => (1 : k) ⊗ₜ[C] o) = ⊤ := by
  rw [eq_top_iff]
  intro t _
  clear ‹t ∈ (⊤ : Submodule k _)›
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a o =>
    have : a ⊗ₜ[C] o = a • ((1 : k) ⊗ₜ[C] o) := by simp [TensorProduct.smul_tmul']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  | add x y hx hy => exact add_mem hx hy
