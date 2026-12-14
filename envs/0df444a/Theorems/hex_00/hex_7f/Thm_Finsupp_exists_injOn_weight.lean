-- Prove2me | Theorems.hex_00.hex_7f.Thm_Finsupp_exists_injOn_weight
-- name    : Finsupp.exists_injOn_weight
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:29:11.153108+00:00
-- url     : https://prove2.me/theorems/007f8987-8ea7-5586-b434-4671e38b2a69
-- title:
--   An injective weight on a finite set of exponent vectors
-- statement:
--   For a finite set T of finitely supported natural exponent vectors on Fin n, there exist natural weights e_i such that the map sending a vector d to the weighted sum of its coordinates is injective on T. This is a separating weight for finite monomial supports.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/TauCeti/RingTheory/MvPolynomial/Kronecker.lean#L39-L53

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Weight

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
The substitution lemmas are from Tau Ceti. The separating weight below is
proved directly with positional notation for this finite-variable application.
-/



open scoped BigOperators

namespace Finsupp



theorem exists_injOn_weight {n : ℕ} (T : Finset (Fin n →₀ ℕ)) :
    ∃ e : Fin n → ℕ, Set.InjOn (weight e) (T : Set (Fin n →₀ ℕ)) := by sorry

end Finsupp

namespace MvPolynomial

open Finsupp

variable {R σ : Type*} [CommSemiring R]





end MvPolynomial
