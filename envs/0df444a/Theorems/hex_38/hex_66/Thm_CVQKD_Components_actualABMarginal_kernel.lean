-- Prove2me | Theorems.hex_38.hex_66.Thm_CVQKD_Components_actualABMarginal_kernel
-- name    : CVQKD.Components.actualABMarginal_kernel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:25.233066+00:00
-- url     : https://prove2.me/theorems/3866a4c6-3f5b-56cd-ad59-c008882c17f3
-- title:
--   actual ABMarginal kernel (Components.ActualABKernel)
-- statement:
--   In the `CVQKD.Components.ActualABKernel` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.actualABMarginal_kernel`) establishes the following result: The full off-diagonal coherent kernel of the actual reduced AB operator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 10 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.actualABMarginal_kernel` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.actualABMarginal_kernel (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β : Amplitudes (ABModes 1)) : inner ℂ (opticalCoherent α) (operator (actualABMarginal Λ) (opticalCoherent β)) = actualABKernel Λ α β`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ActualABKernel.lean#L143-L171

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_49.hex_fb.Def_CVQKD_Components_OffDiagonalGaussianIntegral
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The actual reduced one-copy AB operator and its full off-diagonal kernel.
The operator is a marginal of the original normalized full component ket;
no Gaussian spectrum or reduced-state ansatz enters its definition. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.actualABMarginal_kernel (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α β : Amplitudes (ABModes 1)) :
    inner ℂ (opticalCoherent α) (operator (actualABMarginal Λ) (opticalCoherent β)) =
      actualABKernel Λ α β := by sorry
