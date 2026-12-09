-- Prove2me | solution 1 for DiazModulus.reflect_comp_add_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:27.099546+00:00
-- url     : https://prove2.me/submissions/c282fa4b-a287-4aba-84c4-e44035799591

import Mathlib

open Polynomial

namespace DiazModulus

theorem reflect_comp_add_const_mul_aux_deg {k : Type*} [Field k] (t : k) (a : ℕ) (f : k[X])
    (hf : f.natDegree ≤ a) : (f.comp (X + C t)).natDegree ≤ a := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
  exact hf

/-- `T_{a+b}(fg) = T_a f · T_b g` for `T_a f = X^a f(t + 1/X)`, `deg f ≤ a`, `deg g ≤ b`. -/
theorem reflect_comp_add_const_mul {k : Type*} [Field k] (t : k) (a b : ℕ) (f g : k[X]) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) :
    Polynomial.reflect (a + b) ((f * g).comp (X + C t)) =
      Polynomial.reflect a (f.comp (X + C t)) * Polynomial.reflect b (g.comp (X + C t)) := by
  rw [mul_comp]
  exact reflect_mul _ _ (reflect_comp_add_const_mul_aux_deg t a f hf) (reflect_comp_add_const_mul_aux_deg t b g hg)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (t : k) (a b : ℕ) (f g : k[X]) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) :
    Polynomial.reflect (a + b) ((f * g).comp (X + C t)) =
      Polynomial.reflect a (f.comp (X + C t)) * Polynomial.reflect b (g.comp (X + C t)) :=
  DiazModulus.reflect_comp_add_const_mul t a b f g hf hg
