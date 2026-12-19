-- Prove2me | Theorems.hex_33.hex_23.Thm_CVQKD_Discrete_lift_mass
-- name    : CVQKD.Discrete.lift_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:30.450545+00:00
-- url     : https://prove2.me/theorems/3323db46-202a-500e-bd17-54d46a3e6e56
-- title:
--   lift mass (Discrete.Recovery.Spectator)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Spectator` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.lift_mass`) establishes the following result: Lift a scalar domination, retaining the entire vector of each output. The integral is nonnegative, so there is no undefined-integral convention.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.lift_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.lift_mass {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X} (p : I → ℝ≥0∞) (u : I → E) (w : X → ℝ≥0∞) (v : X → E) (c : ℝ≥0∞) (hmeas : ∀ e : E, Measurable fun x => w x * mass (inner ℂ e (v x))) (hle : ∀ e : E, ∑ i, p i * mass (inner ℂ e (u i)) ≤ c * ∫⁻ x, w x * mass (inner ℂ e (v x)) ∂μ) : ∑ i, p i * mass (u i) ≤ c * ∫⁻ x, w x * mass (v x) ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Spectator.lean#L66-L95

import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution

noncomputable section
/-! Spectator extension of the optical row inequality. Finite partial sums over
an arbitrary Hilbert basis avoid a separability assumption on the spectator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Discrete.lift_mass {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    (p : I → ℝ≥0∞) (u : I → E) (w : X → ℝ≥0∞) (v : X → E) (c : ℝ≥0∞)
    (hmeas : ∀ e : E, Measurable fun x => w x * mass (inner ℂ e (v x)))
    (hle : ∀ e : E, ∑ i, p i * mass (inner ℂ e (u i)) ≤
      c * ∫⁻ x, w x * mass (inner ℂ e (v x)) ∂μ) :
    ∑ i, p i * mass (u i) ≤ c * ∫⁻ x, w x * mass (v x) ∂μ := by sorry
