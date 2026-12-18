-- Prove2me | Theorems.hex_2a.hex_04.Thm_ExponentialCoupling_positive_power_system
-- name    : ExponentialCoupling.positive_power_system
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:18:36.709376+00:00
-- url     : https://prove2.me/theorems/2a04e812-572c-5235-b6e0-7d390cd35b63
-- title:
--   Solving well-founded polynomial-exponential systems with positive powers
-- statement:
--   Let $r$ be a well-founded relation on an index set $I$ and $d_i$ positive integers. Let $Q_i$ be a complex polynomial in $Y_i$ and the pairs $(X_j,Y_j)$ for $r(j,i)$. For every complex target family $t$, the simultaneous equations
--   $$z_i^{d_i}+Q_i(z,e^z)=t_i\qquad(i\in I)$$
--   have a solution. In particular, different equations may use the same earlier coordinates. The index set may be infinite.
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

theorem ExponentialCoupling.positive_power_system {ι : Type*} {r : ι → ι → Prop} (hw : WellFounded r)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (Q : ι → MvPolynomial (ι ⊕ ι) ℂ)
    (hx : ∀ i j, Sum.inl j ∈ (Q i).vars → r j i)
    (hy : ∀ i j, Sum.inr j ∈ (Q i).vars → j = i ∨ r j i)
    (t : ι → ℂ) :
    ∃ z : ι → ℂ, ∀ i, z i ^ d i +
      MvPolynomial.eval (Sum.elim z (fun j => Complex.exp (z j))) (Q i) = t i := by sorry
