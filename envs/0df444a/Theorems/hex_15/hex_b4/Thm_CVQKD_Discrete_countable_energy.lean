-- Prove2me | Theorems.hex_15.hex_b4.Thm_CVQKD_Discrete_countable_energy
-- name    : CVQKD.Discrete.countable_energy
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:06.888024+00:00
-- url     : https://prove2.me/theorems/15b405c6-906f-5738-acd9-17fd303559dc
-- title:
--   countable energy (Discrete.Recovery.SharpSpectator)
-- statement:
--   In the `CVQKD.Discrete.Recovery.SharpSpectator` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.countable_energy`) establishes the following result: Restrict Tonelli to the countable set of nonzero input coordinates.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.countable_energy` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.countable_energy {κ A : Type*} [MeasurableSpace A] {μ : Measure A} (w : κ → ℝ≥0∞) (hw : ∑' k, w k ≠ ∞) (g : κ → A → ℝ≥0∞) (hg : ∀ k, AEMeasurable (g k) μ) (hz : ∀ k, w k = 0 → ∀ z, g k z = 0) : (∫⁻ z, ∑' k, g k z ∂μ) = ∑' k, ∫⁻ z, g k z ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/SharpSpectator.lean#L14-L30

import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator

noncomputable section
/-! Integrability and the sharp constant on the completed spectator space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}

theorem CVQKD.Discrete.countable_energy {κ A : Type*} [MeasurableSpace A] {μ : Measure A}
    (w : κ → ℝ≥0∞) (hw : ∑' k, w k ≠ ∞) (g : κ → A → ℝ≥0∞)
    (hg : ∀ k, AEMeasurable (g k) μ) (hz : ∀ k, w k = 0 → ∀ z, g k z = 0) :
    (∫⁻ z, ∑' k, g k z ∂μ) = ∑' k, ∫⁻ z, g k z ∂μ := by sorry
