-- Prove2me | Theorems.hex_02.hex_21.Thm_WeilConjectures_ArtinApprox_polynomials_le_of_forall_X_mem
-- name    : WeilConjectures.ArtinApprox.polynomials_le_of_forall_X_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:32:48.412481+00:00
-- url     : https://prove2.me/theorems/02218277-21a2-4e49-9320-3550b9a2b27a
-- title:
--   A subalgebra of power series containing the variables contains the polynomials
-- statement:
--   Let $K$ be a field and $R$ a $K$-subalgebra of $K[[X_1,\dots,X_n]]$ containing all the variables $X_i$. Then $R$ contains the image of the polynomial ring $K[X_1,\dots,X_n]$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IsLocalRing MvPolynomial
universe u v
variable (K : Type u) [Field K]
variable {K}

theorem WeilConjectures.ArtinApprox.polynomials_le_of_forall_X_mem {n : ℕ} {R : Subalgebra K (MvPowerSeries (Fin n) K)}
    (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R) :
    (MvPolynomial.coeToMvPowerSeries.algHom K).range ≤ R := by sorry
