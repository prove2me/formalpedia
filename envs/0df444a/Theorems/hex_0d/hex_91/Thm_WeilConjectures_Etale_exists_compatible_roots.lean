-- Prove2me | Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
-- name    : WeilConjectures.Etale.exists_compatible_roots
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:29.630069+00:00
-- url     : https://prove2.me/theorems/0d91c448-bc3c-59ee-80f4-af236d98ae86
-- title:
--   Compatible systems of primitive ℓ-power roots of unity exist in an algebraically closed field
-- statement:
--   Let $K$ be algebraically closed and $\ell$ a prime invertible in $K$. There are $\zeta_\nu\in K$, primitive $\ell^{\nu+1}$-th roots of unity, with $\zeta_{\nu+1}^\ell=\zeta_\nu$ for all $\nu$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

variable {K : Type*} [Field K] [IsAlgClosed K] {ℓ : ℕ} [hℓp : Fact ℓ.Prime]
variable (K)

theorem WeilConjectures.Etale.exists_compatible_roots (hℓ : (ℓ : K) ≠ 0) :
    ∃ ζ : ℕ → K, (∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) ∧ ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν := by sorry
