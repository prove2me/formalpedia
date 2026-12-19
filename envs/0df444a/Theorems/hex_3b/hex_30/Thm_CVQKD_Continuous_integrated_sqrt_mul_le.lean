-- Prove2me | Theorems.hex_3b.hex_30.Thm_CVQKD_Continuous_integrated_sqrt_mul_le
-- name    : CVQKD.Continuous.integrated_sqrt_mul_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:49.063057+00:00
-- url     : https://prove2.me/theorems/3b3090fe-81e8-58cc-b5b0-a22392d71227
-- title:
--   integrated sqrt mul le (Continuous.IntegratedBound)
-- statement:
--   In the `CVQKD.Continuous.IntegratedBound` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Continuous.integrated_sqrt_mul_le`) establishes the following result: The integrated geometric mean is integrable and obeys Cauchy–Schwarz.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 0 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Continuous.integrated_sqrt_mul_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Continuous.integrated_sqrt_mul_le {m e : Y → ℝ} (hm : Integrable m ν) (he : Integrable e ν) (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e) : Integrable (fun y => Real.sqrt (m y * e y)) ν ∧ (∫ y, Real.sqrt (m y * e y) ∂ν) ≤ Real.sqrt (∫ y, m y ∂ν) * Real.sqrt (∫ y, e y ∂ν)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Continuous/IntegratedBound.lean#L23-L51

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem CVQKD.Continuous.integrated_sqrt_mul_le {m e : Y → ℝ}
    (hm : Integrable m ν) (he : Integrable e ν)
    (hm0 : 0 ≤ᵐ[ν] m) (he0 : 0 ≤ᵐ[ν] e) :
    Integrable (fun y => Real.sqrt (m y * e y)) ν ∧
      (∫ y, Real.sqrt (m y * e y) ∂ν) ≤
        Real.sqrt (∫ y, m y ∂ν) * Real.sqrt (∫ y, e y ∂ν) := by sorry
