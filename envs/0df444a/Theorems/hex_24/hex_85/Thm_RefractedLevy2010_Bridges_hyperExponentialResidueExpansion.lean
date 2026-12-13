-- Prove2me | Theorems.hex_24.hex_85.Thm_RefractedLevy2010_Bridges_hyperExponentialResidueExpansion
-- name    : RefractedLevy2010.Bridges.hyperExponentialResidueExpansion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:39.921111+00:00
-- url     : https://prove2.me/theorems/2485bc46-8845-5d5a-a562-8d777c2a515d
-- title:
--   Exact hyperexponential partial fractions, including zero
-- statement:
--   Exact hyperexponential partial fractions, including zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Filter Set RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hyperExponentialResidueExpansion {n : ℕ} (c l q : ℝ) (A α : Fin (n+1) → ℝ)
    (hc : 0 < c) (hl : 0 < l) (hq : 0 < q)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i) (hsum : ∑ i,A i=1)
    (θ : Fin (n+2) → ℝ) (hθ : Function.Injective θ)
    (hRoot : ∀ i, (∀ j, θ i ≠ -α j) ∧ hyperExponent c l A α (θ i)=q) :
    let ψ := hyperExponent c l A α
    ∀ t, (∀ j,t ≠ -α j) → (∀ i,t ≠ θ i) →
    (ψ t-q)⁻¹=∑ i,(deriv ψ (θ i))⁻¹/(t-θ i)  := by sorry
