-- Prove2me | Theorems.hex_38.hex_10.Thm_Mata2024_Bridges_stoppedRegulatorPrefixCash
-- name    : Mata2024.Bridges.stoppedRegulatorPrefixCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:28.080696+00:00
-- url     : https://prove2.me/theorems/3810a9c2-8969-558e-908d-1245f8ae1966
-- title:
--   Stopped Regulator Prefix Cash
-- statement:
--   Stopped Regulator Prefix Cash. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.stoppedRegulatorPrefixCash {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (q : ℝ) (hq : 0 < q) :
    ∃ G : U×ℝ → ℝ≥0∞, Measurable G ∧
      ∀ (u : U) (A : ℝ≥0 → ℝ),
        Monotone A → 0 ≤ A 0 → (∀ t, ContinuousWithinAt A (Ici t) t) →
        ∀ a ≥ 0, (∀ t : ℝ≥0, (t:ℝ) < a → A t = g (t,u)) → G (u,a) = ∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂pathMeasure A := by sorry
