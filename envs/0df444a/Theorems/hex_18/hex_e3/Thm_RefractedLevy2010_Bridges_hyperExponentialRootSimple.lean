-- Prove2me | Theorems.hex_18.hex_e3.Thm_RefractedLevy2010_Bridges_hyperExponentialRootSimple
-- name    : RefractedLevy2010.Bridges.hyperExponentialRootSimple
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:12.874004+00:00
-- url     : https://prove2.me/theorems/18e33a24-2516-5f28-ba23-d6b93d6bb9a9
-- title:
--   All non-pole hyperexponential roots are nonzero and simple
-- statement:
--   Use the positive derivative of the normalized root function and recover the derivative of the unnormalized exponent at a zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set Filter RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hyperExponentialRootSimple {n : ℕ} (c l q : ℝ) (A α : Fin (n+1) → ℝ)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i) (hl : 0 < l) (hq : 0 < q)
    (hsum : ∑ i, A i = 1)
    (t : ℝ) (hp : ∀ i, t ≠ -α i) (h : hyperExponent c l A α t = q) :
    t ≠ 0 ∧ deriv (hyperExponent c l A α) t ≠ 0  := by sorry
