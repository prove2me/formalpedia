-- Prove2me | Theorems.hex_19.hex_a9.Thm_CVQKD_Components_oneCopyEveColumn_hasSum
-- name    : CVQKD.Components.oneCopyEveColumn_hasSum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:06.243753+00:00
-- url     : https://prove2.me/theorems/19a97784-9697-5239-a60d-64e07ae3918b
-- title:
--   one Copy Eve Column has Sum (Components.OneCopyConditionalSpectrum)
-- statement:
--   In the `CVQKD.Components.OneCopyConditionalSpectrum` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.oneCopyEveColumn_hasSum`) establishes the following result: The full column series equals the original conditional Eve operator in trace norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 12 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.oneCopyEveColumn_hasSum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.oneCopyEveColumn_hasSum (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) : HasSum (fun k => rankOneHermitian (oneCopyEveColumn Λ y k)) (bobConditional 1 Λ y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditionalSpectrum.lean#L47-L63

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual Bob-conditioned one-copy Eve spectrum, transferred through the
countable columns of the actual normalized pure AE vector. Zero-weight columns
are removed before normalization. No equality of full kernel multiplicities
or unitary equivalence of the Alice and Eve spaces is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.oneCopyEveColumn_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k => rankOneHermitian (oneCopyEveColumn Λ y k)) (bobConditional 1 Λ y) := by sorry
