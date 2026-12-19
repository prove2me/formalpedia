-- Prove2me | Theorems.hex_47.hex_b9.Thm_CVQKD_Energy_integral_homogeneous_radial
-- name    : CVQKD.Energy.integral_homogeneous_radial
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:07.961359+00:00
-- url     : https://prove2.me/theorems/47b99ce5-bf37-5f74-a88b-ff20d5d13755
-- title:
--   integral homogeneous radial (Energy.PolarIntegral)
-- statement:
--   In the `CVQKD.Energy.PolarIntegral` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.integral_homogeneous_radial`) establishes the following result: Homogeneous angular dependence separates from a radial weight. This identity is proved for the original integrable field, not a new measure.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 0 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.integral_homogeneous_radial` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.integral_homogeneous_radial (g : V → ℂ) (w : ℝ → ℂ) (k : ℕ) (hg : ∀ (r : ℝ), 0 < r → ∀ x : V, g (r • x) = (r ^ k : ℝ) • g x) (hf : Integrable (fun x => w ‖x‖ * g x) μ) : (∫ x, w ‖x‖ * g x ∂μ) = (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ V - 1 + k) : ℝ) • w r) * (∫ u : sphere (0 : V) 1, g u.val ∂μ.toSphere)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/PolarIntegral.lean#L54-L77

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

noncomputable section
/-! A focused homogeneous-integrand interface to Mathlib's existing Haar
polar-coordinate theorem. The unit-sphere measure is left unnormalized;
the optical full-space moments will determine its angular factors exactly. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open MeasureTheory Set Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
  (μ : Measure V) [μ.IsAddHaarMeasure]

theorem CVQKD.Energy.integral_homogeneous_radial (g : V → ℂ) (w : ℝ → ℂ) (k : ℕ)
    (hg : ∀ (r : ℝ), 0 < r → ∀ x : V, g (r • x) = (r ^ k : ℝ) • g x)
    (hf : Integrable (fun x => w ‖x‖ * g x) μ) :
    (∫ x, w ‖x‖ * g x ∂μ) =
      (∫ r in Ioi (0 : ℝ), (r ^ (Module.finrank ℝ V - 1 + k) : ℝ) • w r) *
        (∫ u : sphere (0 : V) 1, g u.val ∂μ.toSphere) := by sorry
