-- Prove2me | Theorems.hex_35.hex_d4.Thm_CVQKD_Components_oneCopyBobVector_aliceBra
-- name    : CVQKD.Components.oneCopyBobVector_aliceBra
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:38.252134+00:00
-- url     : https://prove2.me/theorems/35d4152a-7228-56be-84df-c92ce106b3b6
-- title:
--   one Copy Bob Vector alice Bra (Components.OneCopyTensor)
-- statement:
--   In the `CVQKD.Components.OneCopyTensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.oneCopyBobVector_aliceBra`) establishes the formalized property **one Copy Bob Vector alice Bra** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The actual one-copy Bob/Alice/Eve regrouping and partial optical bra. All three occupation registers are full countable Hilbert spaces.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 12 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.oneCopyBobVector_aliceBra` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.oneCopyBobVector_aliceBra (Λ : ParameterMatrix) (x y : Outcome 1) : eveBra (opticalCoherent x) (oneCopyBobVector Λ y) = retainedVector 1 Λ (x,y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyTensor.lean#L115-L118

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.oneCopyBobVector_aliceBra (Λ : ParameterMatrix) (x y : Outcome 1) :
    eveBra (opticalCoherent x) (oneCopyBobVector Λ y) = retainedVector 1 Λ (x,y) := by sorry
