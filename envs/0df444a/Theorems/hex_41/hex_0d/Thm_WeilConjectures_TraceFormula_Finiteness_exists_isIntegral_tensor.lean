-- Prove2me | Theorems.hex_41.hex_0d.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isIntegral_tensor
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_tensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:02.591796+00:00
-- url     : https://prove2.me/theorems/410d4584-2829-5ef8-984d-ca17db7eeda3
-- title:
--   Generic integrality is preserved by base change
-- statement:
--   If every $c\in C$ becomes integral over $R$ after multiplying by a power of $g$, then every $d\in A\otimes_RC$ becomes integral over $A$ after multiplying by a power of the image of $g$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
set_option backward.isDefEq.respectTransparency.types false
variable {R A C : Type} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

theorem WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_tensor (g : R)
    (hi : ∀ c : C, ∃ n : ℕ, IsIntegral R (algebraMap R C g ^ n * c)) (d : A ⊗[R] C) :
    ∃ n : ℕ, IsIntegral A (algebraMap A (A ⊗[R] C) (algebraMap R A g) ^ n * d) := by sorry
