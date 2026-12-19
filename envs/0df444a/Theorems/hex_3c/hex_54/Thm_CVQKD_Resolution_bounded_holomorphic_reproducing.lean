-- Prove2me | Theorems.hex_3c.hex_54.Thm_CVQKD_Resolution_bounded_holomorphic_reproducing
-- name    : CVQKD.Resolution.bounded_holomorphic_reproducing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:01.895061+00:00
-- url     : https://prove2.me/theorems/3c5414be-99a8-56ff-abf2-66dced6dad32
-- title:
--   bounded holomorphic reproducing (Resolution.Reproducing)
-- statement:
--   In the `CVQKD.Resolution.Reproducing` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.bounded_holomorphic_reproducing`) establishes the following result: Specialized determinant-kernel reproduction for bounded holomorphic scalar functions on the actual matrix ball. All analytic ingredients are proved locally; the measure has the exact manuscript normalization and n=4 is included.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 8, importing 8 definition bundles and 15 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.bounded_holomorphic_reproducing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.bounded_holomorphic_reproducing (n : ℕ) (hn : 4 ≤ n) (f : ParameterMatrix → ℂ) (hfm : Measurable f) (hfd : DifferentiableOn ℂ f matrixBall) (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C) (A : ParameterMatrix) (hA : A ∈ matrixBall) : (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Reproducing.lean#L128-L171

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.Compact

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.bounded_holomorphic_reproducing (n : ℕ) (hn : 4 ≤ n)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfd : DifferentiableOn ℂ f matrixBall)
    (hbound : ∃ C : ℝ, ∀ Z ∈ matrixBall, ‖f Z‖ ≤ C)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A := by sorry
