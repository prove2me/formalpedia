-- Prove2me | Theorems.hex_1c.hex_d4.Thm_CVQKD_TraceClass_HermitianTC_sandwich_densityIntegral
-- name    : CVQKD.TraceClass.HermitianTC.sandwich_densityIntegral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:22.263395+00:00
-- url     : https://prove2.me/theorems/1cd413cd-e1f4-5691-821e-cbf1248004d4
-- title:
--   sandwich density Integral (VirtualSymmetry.CompressionIntegral)
-- statement:
--   In the `CVQKD.VirtualSymmetry.CompressionIntegral` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.sandwich_densityIntegral`) establishes the following result: The actual sandwich commutes with positive trace-norm density integration.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.sandwich_densityIntegral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.sandwich_densityIntegral [SeparableSpace H] [SeparableSpace G] (A : H →L[ℂ] G) {f : X → HermitianTC H} (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) : sandwichMap A (densityIntegral f μ) = densityIntegral (fun x => sandwichMap A (f x)) μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/CompressionIntegral.lean#L27-L42

import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral

noncomputable section
/-! Positive density integration for the actual fixed-copy compression.
All operator integrals below are identified in the complete ambient bounded
operators. The source trace class is never assumed complete. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ENNReal
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.TraceClass.HermitianTC.sandwich_densityIntegral [SeparableSpace H] [SeparableSpace G]
    (A : H →L[ℂ] G) {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    sandwichMap A (densityIntegral f μ) =
      densityIntegral (fun x => sandwichMap A (f x)) μ := by sorry
