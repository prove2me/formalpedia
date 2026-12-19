-- Prove2me | solution 1 for EuclideanPrices.euclidean_prices
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:40:18.148316+00:00
-- url     : https://prove2.me/submissions/dd333492-06cf-4c9d-a9d0-98b7d863001f

import Mathlib
import Definitions.hex_da.hex_0f.Def_EuclideanPrices_Setup

set_option autoImplicit false
open EuclideanPrices
attribute [local instance] Setup.instField Setup.instNormed Setup.instInner Setup.instDecEq

private noncomputable def model : Setup where
  k := ℝ
  K := ℝ
  Tensor := Unit
  W := fun s => if s.card ≤ 2 then Metric.diam (s : Set ℝ) else 0
  W_segment := by
    intro x y
    have h : ({x,y} : Finset ℝ).card ≤ 2 := by
      by_cases e : x = y <;> simp [e]
    rw [if_pos h]
    simp [Metric.diam_pair, dist_eq_norm]
  W_singleton := by intro x; simp
  Delta := fun _ _ => ()
  SpectralPoint := fun _ => Unit
  eval := fun _ _ _ => 1

theorem solution : ¬ (∀ (S : Setup),
    ∃ H : S.Tensor → List S.K → ℝ,
      (∀ (sites : Finset S.K) (q : ℕ), H (S.Delta sites q) sites.toList = S.W sites * log2 (q : ℝ)) ∧
      (∀ (sites : Finset S.K), (∃ u v : S.K, u ∈ sites ∧ v ∈ sites ∧ u ≠ v) →
        ∃ F : S.SpectralPoint sites, ∀ (T : S.Tensor) (x : List S.K), (∀ p ∈ x, p ∈ sites) →
          H T x = S.W sites * log2 (S.eval sites F T)) ∧
      (∀ (T : S.Tensor) (x : List S.K) (t : ℝ), 0 ≤ t →
        H T (x.map (fun p => t • p)) = t * H T x)) := by
  intro claim
  obtain ⟨H, h, -, -⟩ := claim model
  let s : Finset model.K := {(0 : ℝ), (1 : ℝ)}
  have e := (h s 1).symm.trans (h s 2)
  have w : model.W s = 1 := by
    refine (model.W_segment (0 : ℝ) (1 : ℝ)).trans ?_
    change ‖(0 : ℝ) - 1‖ = 1
    norm_num
  rw [w] at e
  norm_num [log2, Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne'] at e
