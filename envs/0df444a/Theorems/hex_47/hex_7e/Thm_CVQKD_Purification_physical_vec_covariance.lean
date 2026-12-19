-- Prove2me | Theorems.hex_47.hex_7e.Thm_CVQKD_Purification_physical_vec_covariance
-- name    : CVQKD.Purification.physical_vec_covariance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:03.021939+00:00
-- url     : https://prove2.me/theorems/477e0189-3820-59eb-8153-b0ced76c2d9b
-- title:
--   physical vec covariance (Purification.PhysicalCovariance)
-- statement:
--   In the `CVQKD.Purification.PhysicalCovariance` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.physical_vec_covariance`) establishes the following result: Covariance of the literal finite vectorization in the actual four-species Hilbert space, without assuming the matrix or the vector is invariant.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 9 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.physical_vec_covariance` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.physical_vec_covariance (n K : ℕ) (U : ModeUnitary n) (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) : passiveAction n U (physicalEmbed n K (CVQKD.Purification.vec C)) = physicalEmbed n K (CVQKD.Purification.vec ((abCutoffRepresentation n K U).val * C * (abCutoffRepresentation n K U).valᴴ))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalCovariance.lean#L62-L69

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct Kronecker
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix

theorem CVQKD.Purification.physical_vec_covariance (n K : ℕ) (U : ModeUnitary n)
    (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    passiveAction n U (physicalEmbed n K (CVQKD.Purification.vec C)) =
      physicalEmbed n K (CVQKD.Purification.vec ((abCutoffRepresentation n K U).val * C *
        (abCutoffRepresentation n K U).valᴴ)) := by sorry
