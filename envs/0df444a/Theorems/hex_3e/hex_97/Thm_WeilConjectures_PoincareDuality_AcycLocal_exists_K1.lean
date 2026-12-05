-- Prove2me | Theorems.hex_3e.hex_97.Thm_WeilConjectures_PoincareDuality_AcycLocal_exists_K1
-- name    : WeilConjectures.PoincareDuality.AcycLocal.exists_K1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:44.896273+00:00
-- url     : https://prove2.me/theorems/3e97d3d0-5af3-5a83-aa7c-9c181eb14fc5
-- title:
--   Finite free algebras have a point over a finite field extension
-- statement:
--   Let $A_1$ be a nonzero finite free $A$-algebra and $\varphi:A\to K$ a map to a field. There is a finite extension $K_1$ of $K$ and a map $A_1\to K_1$ extending $\varphi$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.PoincareDuality.AcycLocal.exists_K1 {A A₁ K : Type} [CommRing A] [CommRing A₁] [Nontrivial A₁] [Algebra A A₁]
    [Module.Free A A₁] [Module.Finite A A₁] [Field K] (φ : A →+* K) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁) (_ : Module.Finite K K₁) (φ₁ : A₁ →+* K₁),
      φ₁.comp (algebraMap A A₁) = (algebraMap K K₁).comp φ := by sorry
