-- Prove2me | Theorems.hex_01.hex_6d.Thm_CVQKD_Discrete_sourceBlock_normalized
-- name    : CVQKD.Discrete.sourceBlock_normalized
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:43:31.63583+00:00
-- url     : https://prove2.me/theorems/016dc127-a348-5679-b317-2bdb9bf80996
-- title:
--   source Block normalized (Discrete.Protocol.Block)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Block` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.sourceBlock_normalized`) establishes the formalized property **source Block normalized** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Sampling a tensor power before arbitrary whole-block processing.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.sourceBlock_normalized` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.sourceBlock_normalized (n : ℕ) : ‖sourceBlock C K n‖ ^ 2 = 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Block.lean#L81-L85

import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks

noncomputable section
/-! Sampling a tensor power before arbitrary whole-block processing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem CVQKD.Discrete.sourceBlock_normalized (n : ℕ) : ‖sourceBlock C K n‖ ^ 2 = 1 := by sorry
