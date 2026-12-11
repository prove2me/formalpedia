-- Prove2me | Theorems.hex_14.hex_48.Thm_Mata2024_Bridges_policySpliceGeometry
-- name    : Mata2024.Bridges.policySpliceGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.367119+00:00
-- url     : https://prove2.me/theorems/14482bb9-8848-532d-a06f-25a2093afada
-- title:
--   Policy Splice Geometry
-- statement:
--   Policy Splice Geometry. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.policySpliceGeometry (T : ℝ≥0) (hT : 0 < T) (x : ℝ)
    (X Y W L R A B : ℝ≥0→ℝ)
    (hX : ∀ t<T, X t = Y t) (hW : ∀ t, X (T+t) = X T+W t)
    (hL : Monotone L ∧ 0 ≤ L 0 ∧ ∀ t, ContinuousWithinAt L (Ici t) t)
    (hR : Monotone R ∧ 0 ≤ R 0 ∧ ∀ t, ContinuousWithinAt R (Ici t) t)
    (hA : Monotone A ∧ 0 ≤ A 0 ∧ ∀ t, ContinuousWithinAt A (Ici t) t)
    (hB : Monotone B ∧ 0 ≤ B 0 ∧ ∀ t, ContinuousWithinAt B (Ici t) t)
    (hReserve : ∀ t, 0 ≤ x+Y t-L t+R t) :
    let l := leftLim (fun a : ℝ => L a.toNNReal) (T:ℝ)
    let r := leftLim (fun a : ℝ => R a.toNNReal) (T:ℝ)
    let y := x+X T-l+r
    let l' (t : ℝ≥0) := if t<T then L t else l+A (t-T)
    let r' (t : ℝ≥0) := if t<T then R t else r+B (t-T)
    (∀ t, 0 ≤ y+W t-A t+B t) →
    (Monotone l' ∧ 0 ≤ l' 0 ∧ ∀ t, ContinuousWithinAt l' (Ici t) t) ∧
    (Monotone r' ∧ 0 ≤ r' 0 ∧ ∀ t, ContinuousWithinAt r' (Ici t) t) ∧
    (∀ t, 0 ≤ x+X t-l' t+r' t) ∧
    (∀ t, l' (T+t)-leftLim (fun a : ℝ => l' a.toNNReal) (T:ℝ) = A t ∧
          r' (T+t)-leftLim (fun a : ℝ => r' a.toNNReal) (T:ℝ) = B t) := by sorry
