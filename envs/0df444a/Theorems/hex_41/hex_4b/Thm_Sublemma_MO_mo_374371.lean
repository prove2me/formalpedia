-- Prove2me | Theorems.hex_41.hex_4b.Thm_Sublemma_MO_mo_374371
-- name    : Sublemma.MO.mo_374371
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:25.067568+00:00
-- url     : https://prove2.me/theorems/414be38d-6e0e-545e-b6ad-4b12063dccaa
-- title:
--   The cone where all elementary symmetric functions are nonnegative
-- statement:
--   # The cone where all elementary symmetric functions are nonnegative
--
--   Source: https://mathoverflow.net/questions/374371
--   Credit: @yhay81
--
--   The question considers the cones `Γ_{k,n} = {x ∈ ℝ^n : σ_1(x) ≥ 0, ..., σ_k(x) ≥ 0}`, where
--   `σ_j` is the `j`-th elementary symmetric function of the coordinates, and remarks that
--   `Γ_{n,n}` is obviously the nonnegative orthant.
--
--   Stated here: that remark. For `x : Fin n → ℝ`, all of `σ_1(x), ..., σ_n(x)` are nonnegative
--   if and only if every coordinate of `x` is nonnegative. Here `σ_j(x)` is
--   `Multiset.esymm (multiset of the coordinates) j`.
--
--   Not stated here: the question itself (self-duality of the cones `Γ_{k,n}`).
-- source:
--   https://mathoverflow.net/questions/374371

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Real.Basic
import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_374371 : ∀ (n : ℕ) (x : Fin n → ℝ),
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 0 ≤ (Finset.univ.val.map x).esymm j) ↔ ∀ i, 0 ≤ x i := by sorry
end Sublemma.MO
