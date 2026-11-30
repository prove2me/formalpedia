-- Prove2me | Theorems.hex_25.hex_aa.Thm_TDudley_exists_dudley_chain
-- name    : TDudley.exists_dudley_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:48.717908+00:00
-- url     : https://prove2.me/theorems/25aa28ca-0063-575b-8247-a1d8777a4801
-- title:
--   TDudley: exists dudley chain
-- statement:
--   The TDudley construction uses the exists dudley chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L385-L449
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L385-L449

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley

theorem TDudley.exists_dudley_chain
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α} {U : Set α}
  (hU_subset : U ⊆ T)
  (hU_finite : U.Finite)
  (D : ℝ) (δ : ℝ)
  (L : ℕ)
  (epsilon : ℕ → ℝ)
  (h_L_def : L = Nat.ceil (Real.logb 2 (D / δ)))
  (h_finite_covering : ∀ m < L, ∃ u, u.Finite ∧ IsSubsetENet T u (epsilon m))
  : ∃ (U_seq : ℕ → Set α) (pi_map : ℕ → α → α),
    (∀ m, (U_seq m).Finite) ∧
    (∀ m, U_seq m ⊆ T) ∧
    (U_seq L = U) ∧
    (∀ m < L, (U_seq m).ncard = subsetENetCard T (epsilon m)) ∧
    (∀ m < L, IsSubsetENet T (U_seq m) (epsilon m)) ∧
    (∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m ∧ dist u (pi_map m u) ≤ epsilon m) := by sorry
