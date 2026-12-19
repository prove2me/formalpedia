-- Prove2me | Theorems.hex_2c.hex_a4.Thm_CVQKD_Discrete_restrict_fullData
-- name    : CVQKD.Discrete.restrict_fullData
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:22.459757+00:00
-- url     : https://prove2.me/theorems/2ca41a18-e5e7-5e5d-b4f6-0dafc0d00f4d
-- title:
--   restrict full Data (Discrete.Matching.FullData)
-- statement:
--   In the `CVQKD.Discrete.Matching.FullData` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.restrict_fullData`) establishes the formalized property **restrict full Data** within the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 9 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.restrict_fullData` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.restrict_fullData {l : ℕ} (T : ScoreTest n m l) : (scoreEvent T).indicator (fullData C N) = dataField T C M N`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/FullData.lean#L29-L36

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)

theorem CVQKD.Discrete.restrict_fullData {l : ℕ} (T : ScoreTest n m l) :
    (scoreEvent T).indicator (fullData C N) = dataField T C M N := by sorry
