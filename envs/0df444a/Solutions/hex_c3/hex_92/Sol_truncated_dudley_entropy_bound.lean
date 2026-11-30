-- Prove2me | solution 1 for truncated_dudley_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:29:58.841461+00:00
-- url     : https://prove2.me/submissions/ca3e8254-43d2-44ee-a098-b472216e7e6e

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_bb.hex_79.Thm_TDudley_IsSubsetENet_of_exists_dist
import Theorems.hex_5e.hex_9c.Thm_TDudley_truncated_dudley_entropy_bound_aux
import Theorems.hex_4b.hex_be.Thm_TDudley_dudleyEntropyIntegral_le_sqrtEntropyIntegral_half

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  {D : ℝ} {δ : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D / 4)
  (h_diam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  (hT_totallyBounded : TotallyBounded T)
  (h_T_nonempty : T.Nonempty)
  (h_integrable_global : Integrable (fun ω => globalOsc (X ω) T) P)
  (h_integrable_local : Integrable (fun ω => localOsc (X ω) T δ) P) :
  ∫ ω, globalOsc (X ω) T ∂P ≤
    2 * ∫ ω, localOsc (X ω) T δ ∂P +
      32 * ∫ ε in Set.Icc (δ / 4) D, sqrtEntropy (ε / 2) T := by
  have hD : 0 < D := by nlinarith
  have h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ TDudley.IsSubsetENet T u ε := by
    intro ε hε
    obtain ⟨u, hu_subset, hu_finite, hu_cover⟩ :=
      finite_approx_of_totallyBounded hT_totallyBounded (ε / 2) (by positivity)
    refine ⟨u, hu_finite, ?_⟩
    exact TDudley.IsSubsetENet.of_exists_dist hu_finite hu_subset
      (fun x hx => by
        have hx_cover := hu_cover hx
        rw [mem_iUnion₂] at hx_cover
        obtain ⟨y, hy_mem, hy_ball⟩ := hx_cover
        exact ⟨y, hy_mem, le_trans (le_of_lt (mem_ball.mp hy_ball)) (by linarith)⟩)
  have h_aux := TDudley.truncated_dudley_entropy_bound_aux hD hδ hδD h_diam h_sg h_finite_cov
    h_T_nonempty h_integrable_global h_integrable_local
  have h_entropy :=
    TDudley.dudleyEntropyIntegral_le_sqrtEntropyIntegral_half hT_totallyBounded h_T_nonempty
      (by positivity : 0 < δ / 4) (D := D)
  calc
    ∫ ω, globalOsc (X ω) T ∂P
        ≤ 2 * ∫ ω, localOsc (X ω) T δ ∂P +
          32 * TDudley.dudleyEntropyIntegral T (δ / 4) D := h_aux
    _ ≤ 2 * ∫ ω, localOsc (X ω) T δ ∂P +
          32 * ∫ ε in Set.Icc (δ / 4) D, sqrtEntropy (ε / 2) T := by
        gcongr
