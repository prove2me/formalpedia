-- Prove2me | Theorems.hex_3b.hex_d2.Thm_CVQKD_Discrete_virtualRow_normalized
-- name    : CVQKD.Discrete.virtualRow_normalized
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:33.817022+00:00
-- url     : https://prove2.me/theorems/3bd21dbf-bf9a-5de3-b7c6-8d0b36c40193
-- title:
--   virtual Row normalized (Discrete.Protocol.Preparation)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Preparation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.virtualRow_normalized`) establishes the formalized property **virtual Row normalized** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Exact finite source representation. Only Alice's virtual input is number-limited. Each signal vector lives in the full one-mode space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.virtualRow_normalized` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.virtualRow_normalized : ∑ k, ‖virtualRow C K k‖ ^ 2 = 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Preparation.lean#L89-L92

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

noncomputable section
/-! Exact finite source representation. Only Alice's virtual input is
number-limited. Each signal vector lives in the full one-mode space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem CVQKD.Discrete.virtualRow_normalized : ∑ k, ‖virtualRow C K k‖ ^ 2 = 1 := by sorry
