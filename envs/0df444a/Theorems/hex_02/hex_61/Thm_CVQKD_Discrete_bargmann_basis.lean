-- Prove2me | Theorems.hex_02.hex_61.Thm_CVQKD_Discrete_bargmann_basis
-- name    : CVQKD.Discrete.bargmann_basis
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:52.668142+00:00
-- url     : https://prove2.me/theorems/0261822f-48b7-5ee8-b6dd-c9c7af17b5bf
-- title:
--   bargmann basis (Discrete.FockColumns)
-- statement:
--   In the `CVQKD.Discrete.FockColumns` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bargmann_basis`) establishes the formalized property **bargmann basis** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!). The power series is handled in the existing occupation Hilbert space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bargmann_basis` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bargmann_basis (z : ℂ) (k : ℕ) : bargmann z (oneModeBasis k) = z ^ k / (rootFac k : ℂ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/FockColumns.lean#L51-L59

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!).
The power series is handled in the existing occupation Hilbert space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem CVQKD.Discrete.bargmann_basis (z : ℂ) (k : ℕ) :
    bargmann z (oneModeBasis k) = z ^ k / (rootFac k : ℂ) := by sorry
