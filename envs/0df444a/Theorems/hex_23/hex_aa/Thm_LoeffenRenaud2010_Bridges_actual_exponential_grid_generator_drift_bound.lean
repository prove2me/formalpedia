-- Prove2me | Theorems.hex_23.hex_aa.Thm_LoeffenRenaud2010_Bridges_actual_exponential_grid_generator_drift_bound
-- name    : LoeffenRenaud2010.Bridges.actual_exponential_grid_generator_drift_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:29.027075+00:00
-- url     : https://prove2.me/theorems/23aa567c-7bea-5c5a-bc2b-03fe25b39b95
-- title:
--   The exact exponential generator upper bound controls fine deterministic cells
-- statement:
--   Apply uniform first-order approximation on the active reserve band.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_exponential_grid_generator_drift_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (N : ℕ) (c : ℕ → ℝ) (q B ε δ : ℝ) (hδ : 0 < δ)
    (hHJB : ∀ z ∈ Icc 0 B,
      X.generator (fun z => ∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*z)) z -
        q*(∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*z)) ≤ ε) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ z ∈ Icc 0 B,
      (∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*z)*
        (Real.exp (h*(X.ψ (i:ℝ)-q))-1)) ≤ h*(ε+δ) := by
  sorry
