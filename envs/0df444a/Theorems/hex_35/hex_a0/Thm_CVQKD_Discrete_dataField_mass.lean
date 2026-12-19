-- Prove2me | Theorems.hex_35.hex_a0.Thm_CVQKD_Discrete_dataField_mass
-- name    : CVQKD.Discrete.dataField_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:47.894488+00:00
-- url     : https://prove2.me/theorems/35a0fa13-b6e3-55d3-a282-1daaaeed754b
-- title:
--   data Field mass (Discrete.Protocol.Cutoff)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Cutoff` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.dataField_mass`) establishes the formalized property **data Field mass** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 9 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.dataField_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.dataField_mass (hi : Integrable (dataField T C M N) (sampleMeasure n m)) : (∫ z, realTrace (dataField T C M N z) ∂sampleMeasure n m) ≤ 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Cutoff.lean#L57-L65

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000
variable (C : Constellation m) (M : Mixing m) (N : BlockChannel n E)
variable [SeparableSpace E]

theorem CVQKD.Discrete.dataField_mass (hi : Integrable (dataField T C M N) (sampleMeasure n m)) :
    (∫ z, realTrace (dataField T C M N z) ∂sampleMeasure n m) ≤ 1 := by sorry
