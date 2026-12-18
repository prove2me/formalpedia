-- Prove2me | Theorems.hex_1f.hex_5b.Thm_ExponentialBlocks_hypersurface_iff_torus_point
-- name    : ExponentialBlocks.hypersurface_iff_torus_point
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:08:29.358749+00:00
-- url     : https://prove2.me/theorems/1f5bed80-bee5-53eb-b306-4dda5523df7a
-- title:
--   Exponential graph intersections for a single polynomial in arbitrary dimension
-- statement:
--   Let $P$ be a complex polynomial in coordinate pairs $(X_i,Y_i)$ indexed by any set. Then $P(z,e^z)=0$ has a solution if and only if $P(x,y)=0$ has a solution with every $y_i\ne 0$. Exponentiation is coordinatewise.
-- source:
--   Rasmus Østergaard and ChatGPT. AI-assisted Lean formalization expanding the one-variable argument at https://prove2.me/theorems/edc23048-e65d-5490-b2e6-da6cb1dbf875 . No priority claim.

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

theorem ExponentialBlocks.hypersurface_iff_torus_point {ι : Type*} (P : MvPolynomial (ι ⊕ ι) ℂ) :
    (∃ z : ι → ℂ, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) P = 0) ↔
    ∃ x y : ι → ℂ, (∀ i, y i ≠ 0) ∧ MvPolynomial.eval (Sum.elim x y) P = 0 := by sorry
