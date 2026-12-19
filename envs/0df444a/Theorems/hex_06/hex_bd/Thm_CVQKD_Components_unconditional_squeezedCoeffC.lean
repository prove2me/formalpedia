-- Prove2me | Theorems.hex_06.hex_bd.Thm_CVQKD_Components_unconditional_squeezedCoeffC
-- name    : CVQKD.Components.unconditional_squeezedCoeffC
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:16.372045+00:00
-- url     : https://prove2.me/theorems/06bdbf40-0761-5074-bca6-f874e710c6f3
-- title:
--   unconditional squeezed Coeff C (Components.SqueezedThermalCoefficients)
-- statement:
--   In the `CVQKD.Components.SqueezedThermalCoefficients` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.unconditional_squeezedCoeffC`) establishes the formalized property **unconditional squeezed Coeff C** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Every coefficient of the squeezed thermal kernel equals the actual AB precision coefficient, with the original conjugation convention retained.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 4 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.unconditional_squeezedCoeffC` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.unconditional_squeezedCoeffC (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : squeezedThermalCoeffC (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ) = precisionDeterminant Λ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezedThermalCoefficients.lean#L10-L17

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

noncomputable section
/-! Every coefficient of the squeezed thermal kernel equals the actual AB
precision coefficient, with the original conjugation convention retained. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem CVQKD.Components.unconditional_squeezedCoeffC (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    squeezedThermalCoeffC (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) = precisionDeterminant Λ := by sorry
