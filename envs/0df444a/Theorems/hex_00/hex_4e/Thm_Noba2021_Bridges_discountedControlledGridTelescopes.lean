-- Prove2me | Theorems.hex_00.hex_4e.Thm_Noba2021_Bridges_discountedControlledGridTelescopes
-- name    : Noba2021.Bridges.discountedControlledGridTelescopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:32.874916+00:00
-- url     : https://prove2.me/theorems/004e9f3a-424a-5e58-8960-361ac4f6d9ad
-- title:
--   Exact controlled grid ledger with bounded generator error
-- statement:
--   Telescope the finite discounted cash ledger while retaining the signed cash-chord correction and occupation term.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.discountedControlledGridTelescopes (N : ℕ) (δ D : ℝ) (hδ : 0≤δ) (hD : 0≤D)
    (b W L R C G V : ℕ → ℝ) (hb : ∀ i<N, b (i+1)∈Icc 0 1)
    (hStep : ∀ i<N, W (i+1)+L i-R i=b (i+1)*(V i+C i))
    (hApprox : ∀ i<N, |b (i+1)*V i-W i-δ*G i|≤δ*D) :
    |W N-W 0 + (∑ i ∈ Finset.range N, L i) -
      (∑ i ∈ Finset.range N, R i) -
      δ*(∑ i ∈ Finset.range N, G i) -
      (∑ i ∈ Finset.range N, b (i+1)*C i)|≤(N:ℝ)*δ*D := by sorry
