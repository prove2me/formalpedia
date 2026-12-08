-- Prove2me | Theorems.hex_06.hex_32.Thm_Noba2018_Periodic_expected_actual_stopped_source_mesh_tendsto
-- name    : Noba2018.Periodic.expected_actual_stopped_source_mesh_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:47:33.460523+00:00
-- url     : https://prove2.me/theorems/0632524e-cb87-564a-8906-6a8dbc293337
-- title:
--   Expected actual stopped source mesh tendsto
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_af.hex_4c.Thm_Noba2018_Periodic_expected_uniform_left_source_mesh_tendsto_v2
import Theorems.hex_b6.hex_2e.Thm_Noba2018_Periodic_expected_discounted_source_cell

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.expected_actual_stopped_source_mesh_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (H : ℝ≥0) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (q R : ℝ) (hq : 0 ≤ q) (G w : ℝ → ℝ)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hw : Measurable w) (M : ℝ) (hM : ∀ z, ‖w z‖ ≤ M)
    (hBand : ∀ ω s, s < θ ω → U s ω ∈ Icc 0 R)
    (hV : ∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (u : ℕ → ℕ → ℝ≥0) (Δ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m t, ∃ i, t ≤ u m i) (hH : ∀ m, u m (K m) = H)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hWidth : ∀ m i, u m (i+1) = u m i+Δ m) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hActive : ∀ m i, MeasurableSet[𝓕 (u m i)] {ω | u m i < θ ω})
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ z ∈ Icc (0 : ℝ) R,
      |Real.exp (-q*(Δ m : ℝ)) * (∫ η, w (z+L.X (Δ m) η) ∂P) -
        w z - (Δ m : ℝ)*G z| ≤ (Δ m : ℝ)*ε) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let S := fun m i ω => if u m i < θ ω then
      Real.exp (-q*(u m (i+1) : ℝ))*w (U (u m i) ω+(L.X (u m (i+1)) ω-L.X (u m i) ω)) -
      Real.exp (-q*(u m i : ℝ))*w (U (u m i) ω) else 0
    (∀ m, Integrable (fun ω => ∑ i ∈ Finset.range (K m), S m i ω) P) ∧
    Tendsto (fun m => ∫ ω, ∑ i ∈ Finset.range (K m), S m i ω ∂P) atTop
      (𝓝 (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P))) := by sorry
