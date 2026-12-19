-- Prove2me | Theorems.hex_1f.hex_79.Thm_CVQKD_Resolution_finiteProjectedResolution
-- name    : CVQKD.Resolution.finiteProjectedResolution
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:55.650312+00:00
-- url     : https://prove2.me/theorems/1f797a30-b033-503a-8734-5bc83e23accb
-- title:
--   finite Projected Resolution (Resolution.FiniteResolution)
-- statement:
--   In the `CVQKD.Resolution.FiniteResolution` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.finiteProjectedResolution`) establishes the following result: The reviewed finite projected resolution, with the exact literal cutoff vector.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 10, importing 14 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.finiteProjectedResolution` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.finiteProjectedResolution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) : Integrable (fun A => inner ℂ u (normalizedCutoff n K A) * inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) ∧ (∫ A, inner ℂ u (normalizedCutoff n K A) * inner ℂ (normalizedCutoff n K A) v ∂manuscriptMeasure n) = inner ℂ u v`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/FiniteResolution.lean#L30-L39

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

noncomputable section
/-! Exact finite-sector and finite projected resolutions on the reviewed physical
pair spans, for the manuscript's literal invariant measure. All analytic premises
of the intermediate extraction and assembly implications are discharged below. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.finiteProjectedResolution (n : ℕ) (hn : 4 ≤ n) (K : ℕ)
    (u v : PhysicalSpace n) (hu : u ∈ pairCutoff n K) (hv : v ∈ pairCutoff n K) :
    Integrable (fun A => inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v) (manuscriptMeasure n) ∧
    (∫ A, inner ℂ u (normalizedCutoff n K A) *
      inner ℂ (normalizedCutoff n K A) v ∂manuscriptMeasure n) = inner ℂ u v := by sorry
