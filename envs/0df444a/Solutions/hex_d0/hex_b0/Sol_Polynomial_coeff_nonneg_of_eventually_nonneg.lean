-- Prove2me | solution 1 for Polynomial.coeff_nonneg_of_eventually_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:53:13.253737+00:00
-- url     : https://prove2.me/submissions/71c58114-2a19-4f11-8bd6-4cdd7aa4c0e7

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Theorems.hex_9b.hex_6e.Thm_Polynomial_eventually_eval_natCast_neg_of_leadingCoeff_neg

set_option autoImplicit true
open Polynomial
open Filter
namespace Polynomial
theorem _root_.solution {p : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (h : ∀ᶠ t : ℕ in atTop, 0 ≤ p.eval (t : ℚ)) : 0 ≤ p.coeff n := by
  by_contra hneg
  rw [not_le] at hneg
  have hn : p.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero hp hneg.ne
  have hlc : p.leadingCoeff < 0 := by rwa [leadingCoeff, hn]
  obtain ⟨t, ht₁, ht₂⟩ :=
    (h.and (eventually_eval_natCast_neg_of_leadingCoeff_neg hlc)).exists
  exact absurd (ht₁.trans_lt ht₂) (lt_irrefl _)
end Polynomial
