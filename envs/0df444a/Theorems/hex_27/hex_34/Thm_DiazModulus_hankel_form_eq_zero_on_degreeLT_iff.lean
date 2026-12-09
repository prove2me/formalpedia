-- Prove2me | Theorems.hex_27.hex_34.Thm_DiazModulus_hankel_form_eq_zero_on_degreeLT_iff
-- name    : DiazModulus.hankel_form_eq_zero_on_degreeLT_iff
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:42.249478+00:00
-- url     : https://prove2.me/theorems/27346ddb-e78b-56a6-8b0b-da17ac661db7
-- title:
--   The Hankel form (f, g) ↦ ψ(fg) vanishes on P_m × P_m if and only if the linear form ψ vanishes on P_{2m}
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. Let $k$ be a field, $\psi : k[X] \to k$ a $k$-linear form and $m \ge 0$. Then $\psi(fg) = 0$ for all $f, g \in P_m$ if and only if $\psi(h) = 0$ for all $h \in P_{2m}$.
-- source:
--   Standard; stated for Step 1 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- The Hankel form of `ψ` vanishes on `P_m × P_m` iff `ψ` vanishes on `P_{2m}`. -/
theorem hankel_form_eq_zero_on_degreeLT_iff {k : Type*} [Field k] (ψ : k[X] →ₗ[k] k) (m : ℕ) :
    (∀ f ∈ degreeLT k (m + 1), ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
      ∀ h ∈ degreeLT k (2 * m + 1), ψ h = 0 := by
  sorry

end DiazModulus
