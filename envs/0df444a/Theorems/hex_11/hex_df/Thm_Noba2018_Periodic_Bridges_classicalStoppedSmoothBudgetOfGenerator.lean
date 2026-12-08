-- Prove2me | Theorems.hex_11.hex_df.Thm_Noba2018_Periodic_Bridges_classicalStoppedSmoothBudgetOfGenerator
-- name    : Noba2018.Periodic.Bridges.classicalStoppedSmoothBudgetOfGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T21:08:57.333477+00:00
-- url     : https://prove2.me/theorems/11df3f3e-f6e6-5254-bdda-82a98672d90d
-- title:
--   Stopped Smooth Classical Dividend Budget from the Generator
-- statement:
--   Identify the limiting true source rows with the nonpositive generator on the physical stopped interval and apply the exact classical funded cash mesh.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_75.hex_94.Thm_Noba2018_Periodic_Bridges_classicalStoppedSmoothBudgetOfSourceMesh
import Theorems.hex_cf.hex_d1.Thm_Noba2018_Periodic_Bridges_classicalControlledSourceMeshData
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_06.hex_32.Thm_Noba2018_Periodic_expected_actual_stopped_source_mesh_tendsto
import Theorems.hex_aa.hex_13.Thm_Noba2018_Periodic_right_mesh_terminal_integral_tendsto
import Theorems.hex_fa.hex_07.Thm_Noba2018_Periodic_expected_periodic_paid_mesh_closed_stop_tendsto
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- A bounded local test with nonpositive discounted generator on the
strictly positive shifted reserve band gives the actual smooth stopped
classical budget. This is the deterministic-clock specialization of the
verified stationary-increment mesh, not a random-duration Markov argument. -/

theorem Noba2018.Periodic.Bridges.classicalStoppedSmoothBudgetOfGenerator (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q M : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hD : IsAdmissible X x D) [𝓕.IsRightContinuous]
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0)
    (hStop : IsStoppingTime 𝓕 (fun ω => (θ ω : ℝ≥0∞)))
    (hHθ : ∀ ω, θ ω ≤ H)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R)
    (w G : ℝ → ℝ) (hw : Differentiable ℝ w) (hMono : Monotone w)
    (hw' : ∀ z ∈ Icc 0 (R+δ), 1 ≤ deriv w z) (hM : ∀ z, ‖w z‖ ≤ M)
    (hG : ContinuousOn G (Icc 0 (R+δ))) (hGm : Measurable G)
    (hGneg : ∀ z ∈ Icc δ (R+δ), G z ≤ 0)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc 0 (R+δ),
      |Real.exp (-q*h) * (∫ η, w (z+X.X h.toNNReal η) ∂P) - w z - h*G z| ≤ h*ε) :
    let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
    let T := fun ω => Real.exp (-q * (θ ω : ℝ)) * w (x + δ + X.X (θ ω) ω - A (θ ω) ω)
    let C := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    Integrable T P ∧ Integrable C P ∧ (∫ ω, T ω + C ω ∂P) ≤ w (x+δ) := by sorry
