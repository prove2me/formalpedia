-- Prove2me | solution 1 for GlobalTheory.GoodMetric.contDiffAt_aeval_int
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:07:45.838779+00:00
-- url     : https://prove2.me/submissions/85f2e300-3a29-452b-9f47-9f313b6af611

import Mathlib

noncomputable section
open AlgebraicGeometry MvPolynomial
open Filter Topology
open scoped Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem solution {σ : Type} {k : WithTop ℕ∞} {f : E → σ → ℂ} {z : E}
    (hf : ∀ s, ContDiffAt ℝ k (fun x => f x s) z) (P : MvPolynomial σ ℤ) :
    ContDiffAt ℝ k (fun x => aeval (f x) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p s hp => simpa only [map_mul, aeval_X] using hp.mul (hf s)
