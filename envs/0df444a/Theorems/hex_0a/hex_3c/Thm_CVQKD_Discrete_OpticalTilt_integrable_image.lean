-- Prove2me | Theorems.hex_0a.hex_3c.Thm_CVQKD_Discrete_OpticalTilt_integrable_image
-- name    : CVQKD.Discrete.OpticalTilt.integrable_image
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:44.491545+00:00
-- url     : https://prove2.me/theorems/0a3cc9c0-7dc0-562f-80d3-bf5105fc9864
-- title:
--   integrable image (Discrete.Protocol.Transport)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Transport` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.OpticalTilt.integrable_image`) establishes the formalized property **integrable image** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Transport of the actual weak quadratic form through arbitrary complex coherent superpositions. No mixed-overlap assumptions.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 9 definition bundles and 10 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.OpticalTilt.integrable_image` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.OpticalTilt.integrable_image (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall) {b : ParameterMatrix → ℂ} (hi : Integrable b μ) : Integrable (fun X => (b X * T.weight n X) • normalizedCoherent n (T.F X)) μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Transport.lean#L84-L94

import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Parallel.SourceReplacement
variable {μ : Measure ParameterMatrix}

theorem CVQKD.Discrete.OpticalTilt.integrable_image (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall)
    {b : ParameterMatrix → ℂ} (hi : Integrable b μ) :
    Integrable (fun X => (b X * T.weight n X) • normalizedCoherent n (T.F X)) μ := by sorry
