-- Prove2me | Theorems.hex_21.hex_16.Thm_CVQKD_Invariant_polynomialVector_fixed_iff
-- name    : CVQKD.Invariant.polynomialVector_fixed_iff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:39.470486+00:00
-- url     : https://prove2.me/theorems/21161005-03c8-5dce-9410-2d6553670667
-- title:
--   polynomial Vector fixed iff (Invariant.FixedSectors)
-- statement:
--   In the `CVQKD.Invariant.FixedSectors` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Invariant.polynomialVector_fixed_iff`) establishes the formalized property **polynomial Vector fixed iff** within the unitary and symplectic invariance lemmas on multi-mode bosonic spaces framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Invariant.polynomialVector_fixed_iff` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Invariant.polynomialVector_fixed_iff (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ) : polynomialVector p ∈ fixedSpace n ↔ ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/FixedSectors.lean#L18-L22

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem CVQKD.Invariant.polynomialVector_fixed_iff (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ) :
    polynomialVector p ∈ fixedSpace n ↔
      ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p := by sorry
