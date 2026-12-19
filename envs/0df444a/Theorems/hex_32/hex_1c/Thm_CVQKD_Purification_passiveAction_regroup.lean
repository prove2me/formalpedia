-- Prove2me | Theorems.hex_32.hex_1c.Thm_CVQKD_Purification_passiveAction_regroup
-- name    : CVQKD.Purification.passiveAction_regroup
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:50.87949+00:00
-- url     : https://prove2.me/theorems/321ceabc-d56d-5edc-a6b6-6bf2886e3bfe
-- title:
--   passive Action regroup (Purification.PhysicalCovariance)
-- statement:
--   In the `CVQKD.Purification.PhysicalCovariance` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.passiveAction_regroup`) establishes the following result: The existing passive action is literally W tensor conjugate W after the explicit mode permutation, on the complete physical Hilbert space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 10 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.passiveAction_regroup` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.passiveAction_regroup (n : ℕ) (U : ModeUnitary n) (x : PhysicalSpace n) : modeRename (regroupABCopy n) (passiveAction n U x) = secondQuantization (blockUnitary (abUnitary n U) (Matrix.UnitaryGroup.map_star (abUnitary n U))) (modeRename (regroupABCopy n) x)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalCovariance.lean#L10-L20

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct Kronecker
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix

theorem CVQKD.Purification.passiveAction_regroup (n : ℕ) (U : ModeUnitary n) (x : PhysicalSpace n) :
    modeRename (regroupABCopy n) (passiveAction n U x) =
      secondQuantization (blockUnitary (abUnitary n U) (Matrix.UnitaryGroup.map_star (abUnitary n U)))
        (modeRename (regroupABCopy n) x) := by sorry
