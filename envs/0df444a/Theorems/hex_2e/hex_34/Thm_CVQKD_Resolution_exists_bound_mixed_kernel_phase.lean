-- Prove2me | Theorems.hex_2e.hex_34.Thm_CVQKD_Resolution_exists_bound_mixed_kernel_phase
-- name    : CVQKD.Resolution.exists_bound_mixed_kernel_phase
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:05.03216+00:00
-- url     : https://prove2.me/theorems/2e345b20-82ed-513f-a13e-345c2f3dd287
-- title:
--   exists bound mixed kernel phase (Resolution.KernelBound)
-- statement:
--   In the `CVQKD.Resolution.KernelBound` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.exists_bound_mixed_kernel_phase`) establishes the following result: Uniform bound in the orientation needed for scalar Fourier extraction, including an arbitrary scalar phase on the fixed interior parameter.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.exists_bound_mixed_kernel_phase` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.exists_bound_mixed_kernel_phase (n : ℕ) (A : ParameterMatrix) (hA : A ∈ matrixBall) : ∃ C : ℝ, ∀ Z ∈ matrixBall, ∀ t : ℂ, ‖t‖ = 1 → ‖((1 - Zᴴ * (t • A)).det)⁻¹ ^ n‖ ≤ C`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/KernelBound.lean#L104-L116

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Topology.Order.Compact

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open Set Matrix Topology Filter
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.exists_bound_mixed_kernel_phase (n : ℕ) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) :
    ∃ C : ℝ, ∀ Z ∈ matrixBall, ∀ t : ℂ, ‖t‖ = 1 →
      ‖((1 - Zᴴ * (t • A)).det)⁻¹ ^ n‖ ≤ C := by sorry
