-- Prove2me | Theorems.hex_26.hex_22.Thm_ExponentialCoupling_triangular_surjective
-- name    : ExponentialCoupling.triangular_surjective
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:18:42.985865+00:00
-- url     : https://prove2.me/theorems/2622e976-259b-5d89-afbe-df17f86d4e80
-- title:
--   Surjectivity of triangular polynomial-exponential systems with nonconstant slices
-- statement:
--   Let $r$ be a well-founded relation on an index set $I$. Each complex polynomial $P_i$ may use $(X_i,Y_i)$ and the pairs $(X_j,Y_j)$ for $r(j,i)$. For every assignment $(w_j,e^{w_j})$ to the predecessors of $i$, suppose some $b\ne 0$ makes the resulting polynomial in $X_i$ nonconstant when $Y_i=b$. Then $z\mapsto(P_i(z,e^z))_{i\in I}$ is surjective on $\mathbb C^I$. The choice of $b$ may depend on the assignment.
-- source:
--   Rasmus Østergaard and ChatGPT. AI-assisted formalization extending the one-coordinate argument from https://prove2.me/theorems/edc23048-e65d-5490-b2e6-da6cb1dbf875 to triangular systems. No claim of priority.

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
open scoped Classical

theorem ExponentialCoupling.triangular_surjective {ι : Type*} {r : ι → ι → Prop} (hw : WellFounded r)
    (P : ι → MvPolynomial (ι ⊕ ι) ℂ)
    (ht : ∀ i j, (Sum.inl j ∈ (P i).vars ∨ Sum.inr j ∈ (P i).vars) → j = i ∨ r j i)
    (hv : ∀ (i : ι) (w : ι → ℂ), ∃ b : ℂ, b ≠ 0 ∧ ∃ a c : ℂ,
      MvPolynomial.eval (Sum.elim (fun j => if j = i then a else w j)
        (fun j => if j = i then b else Complex.exp (w j))) (P i) ≠
      MvPolynomial.eval (Sum.elim (fun j => if j = i then c else w j)
        (fun j => if j = i then b else Complex.exp (w j))) (P i)) :
    Function.Surjective (fun z : ι → ℂ => fun i =>
      MvPolynomial.eval (Sum.elim z (fun j => Complex.exp (z j))) (P i)) := by sorry
