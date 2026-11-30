-- Prove2me | Theorems.hex_25.hex_16.Thm_NullConeCut_finrank_le_of_cofinal_quarter_gap
-- name    : NullConeCut.finrank_le_of_cofinal_quarter_gap
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:48:10.31289+00:00
-- url     : https://prove2.me/theorems/25166383-fc50-4ce5-99d1-5690bbdb1321
-- title:
--   Dimension ceiling from cofinal signed cuts with a quarter gap
-- statement:
--   Fix a Hilbert basis whose weights are bounded below by $c>0$. Suppose every finite set of basis labels is contained in a cut with normalized response at most $\delta/4$ in absolute value. On these cuts the signed amplitude equals the total weight times the response minus $\delta/2$ inside the parentheses, and has absolute value at most $B$. Then the space is finite-dimensional and its dimension is at most $4B/(c\delta)$, with $\delta>0$.
-- source:
--   Justin Candler, section 5.2 review and finite closure note. This theorem requires the good complete-cycle cuts to be cofinal among finite sets of basis labels. The amplitude bound is an independent input. https://doi.org/10.5281/zenodo.24585121

import Mathlib.Analysis.InnerProductSpace.l2Space

theorem NullConeCut.finrank_le_of_cofinal_quarter_gap {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (w : ι → ℝ) (response Z : Finset ι → ℝ) {c δ B : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (floor : ∀ i, c ≤ w i)
    (cofinal : ∀ S : Finset ι, ∃ P : Finset ι, S ⊆ P ∧ |response P| ≤ δ / 4 ∧
      Z P = (∑ i ∈ P, w i) * (response P - δ / 2) ∧ |Z P| ≤ B) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ 4 * B / (c * δ) := by sorry
