-- Prove2me | Theorems.hex_20.hex_b3.Thm_CVQKD_Heterodyne_secondQuantization_opticalCoherent
-- name    : CVQKD.Heterodyne.secondQuantization_opticalCoherent
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:32.782286+00:00
-- url     : https://prove2.me/theorems/20b37545-aca2-585c-b8c6-043ac923f918
-- title:
--   second Quantization optical Coherent (Heterodyne.Covariance)
-- statement:
--   In the `CVQKD.Heterodyne.Covariance` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Heterodyne.secondQuantization_opticalCoherent`) establishes the following result: The ordinary coherent ket transforms by the literal one-particle unitary.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Heterodyne.secondQuantization_opticalCoherent` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Heterodyne.secondQuantization_opticalCoherent (U : Matrix.unitaryGroup M ℂ) (α : Amplitudes M) : secondQuantization U (opticalCoherent α) = opticalCoherent (unitaryAmplitude M U α)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Covariance.lean#L25-L46

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Actual ordinary-coherent covariance for the physical passive action.
Both honest records transform by U because the second recorded amplitude is
complex conjugated before forming the optical ket. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open Matrix MvPolynomial
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Invariant CVQKD.Purification CVQKD.VirtualSymmetry
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem CVQKD.Heterodyne.secondQuantization_opticalCoherent (U : Matrix.unitaryGroup M ℂ) (α : Amplitudes M) :
    secondQuantization U (opticalCoherent α) = opticalCoherent (unitaryAmplitude M U α) := by sorry
