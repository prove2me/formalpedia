-- Prove2me | Theorems.hex_06.hex_32.Thm_CVQKD_Operator_lintegral_manuscriptMeasure_singularSquares
-- name    : CVQKD.Operator.lintegral_manuscriptMeasure_singularSquares
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:18.334266+00:00
-- url     : https://prove2.me/theorems/063268f2-f945-5163-b7f9-7b915cf751e3
-- title:
--   lintegral manuscript Measure singular Squares (Operator.RadialPushforward)
-- statement:
--   In the `CVQKD.Operator.RadialPushforward` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.lintegral_manuscriptMeasure_singularSquares`) establishes the following result: Exact invariant-measure radial formula. The parameter domain is the actual open matrix ball, and the right side uses the established q_n.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 7 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.lintegral_manuscriptMeasure_singularSquares` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.lintegral_manuscriptMeasure_singularSquares (n : ℕ) (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (hsym : ∀ x y, F x y = F y x) : (∫⁻ A, F (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n) = ∫⁻ p in Gaussian.unitSquare, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2 ∂(volume.prod volume)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialPushforward.lean#L72-L141

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.lintegral_manuscriptMeasure_singularSquares (n : ℕ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A, F (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n) =
      ∫⁻ p in Gaussian.unitSquare, ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) *
        F p.1 p.2 ∂(volume.prod volume) := by sorry
