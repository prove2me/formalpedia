-- Prove2me | Theorems.hex_1d.hex_a5.Thm_CVQKD_Discrete_spectral_action
-- name    : CVQKD.Discrete.spectral_action
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:52.509185+00:00
-- url     : https://prove2.me/theorems/1da5b3da-86f6-5749-aea9-4038744c5f07
-- title:
--   spectral action (Discrete.Moment.Rows)
-- statement:
--   In the `CVQKD.Discrete.Moment.Rows` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.spectral_action`) establishes the formalized property **spectral action** within the moment-matrix rows, thermal majorants, spectral weights, and marginal moment formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.spectral_action` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.spectral_action {ρ : HermitianTC H} (q : J → ℝ) (e : J → H) (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ) (x : H) : HasSum (fun j => q j • (inner ℂ (e j) x • e j)) (operator ρ x)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Rows.lean#L16-L21

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Discrete.spectral_action {ρ : HermitianTC H} (q : J → ℝ) (e : J → H)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ) (x : H) :
    HasSum (fun j => q j • (inner ℂ (e j) x • e j)) (operator ρ x) := by sorry
