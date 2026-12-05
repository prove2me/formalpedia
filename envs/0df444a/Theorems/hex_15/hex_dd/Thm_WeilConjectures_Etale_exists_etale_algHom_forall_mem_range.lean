-- Prove2me | Theorems.hex_15.hex_dd.Thm_WeilConjectures_Etale_exists_etale_algHom_forall_mem_range
-- name    : WeilConjectures.Etale.exists_etale_algHom_forall_mem_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:32.538858+00:00
-- url     : https://prove2.me/theorems/15dda9fb-87f9-5e8a-acf3-20d184d6a036
-- title:
--   Simple roots of a polynomial in a field are reached by an étale algebra
-- statement:
--   Let $A$ be a ring, $\Omega$ a field over $A$, $F\in A[X]$ whose leading coefficient is nonzero in $\Omega$, and $\gamma_1,\dots,\gamma_k\in\Omega$ simple roots of $F$. There is an étale $A$-algebra $A'$ with an $A$-algebra map $A'\to\Omega$ whose image contains all $\gamma_j$.
-- source:
--   Auxiliary lemma of this formalization (commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial
universe u v
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.Etale.exists_etale_algHom_forall_mem_range {A : Type u} {Ω : Type v} [CommRing A] [Field Ω]
    [Algebra A Ω] (F : A[X]) (hlc : algebraMap A Ω F.leadingCoeff ≠ 0) (l : List Ω)
    (hl : ∀ γ ∈ l, aeval γ F = 0 ∧ aeval γ (derivative F) ≠ 0) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω), ∀ γ ∈ l, γ ∈ φ.range := by sorry
