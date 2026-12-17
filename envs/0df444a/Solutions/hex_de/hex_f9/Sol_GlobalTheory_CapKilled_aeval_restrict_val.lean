-- Prove2me | solution 1 for GlobalTheory.CapKilled.aeval_restrict_val
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:39:54.738164+00:00
-- url     : https://prove2.me/submissions/1210197a-6ca6-43ac-96e7-f0da81654331

import Mathlib

open NumberField
noncomputable section
open Polynomial

theorem solution {M : Type} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) (p : Submodule ℂ M)
    (h : ∀ x ∈ p, f x ∈ p) (P : ℂ[X]) (v : p) :
    ((aeval (f.restrict h) P) v : M) = aeval f P (v : M) := by
  induction P using Polynomial.induction_on generalizing v with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp, hq]
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = (C a * X ^ n) * X by ring, map_mul (aeval (f.restrict h)) (C a * X ^ n) X,
      map_mul (aeval f) (C a * X ^ n) X, aeval_X, aeval_X, Module.End.mul_apply,
      Module.End.mul_apply, ih, LinearMap.coe_restrict_apply]
