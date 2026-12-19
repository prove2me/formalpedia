-- Prove2me | Theorems.hex_1b.hex_ec.Thm_CVQKD_Discrete_Tests_field_facts
-- name    : CVQKD.Discrete.Tests.field_facts
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:05:10.562338+00:00
-- url     : https://prove2.me/theorems/1becb42f-2a80-5236-9f6d-e303ec7f72d5
-- title:
--   field facts (Discrete.Protocol.Reduction)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Reduction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Tests.field_facts`) establishes the formalized property **field facts** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 14, importing 18 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Tests.field_facts` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Tests.field_facts (K : ℕ) (x : Joint n (CanonicalCopy n)) : Integrable (P.field N e he K x) (sampleMeasure n m) ∧ (∫ z, realTrace (P.field N e he K x z) ∂sampleMeasure n m) = retainedMass P.score (samplingMap C M) (recoveryChannel n K (toTC (photonTruncate K (sourceInput C M N))) e) (fixedEnsemble n K).unitary x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Reduction.lean#L28-L37

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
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
variable {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
variable {C : Constellation m} {M : Mixing m} (P : Tests n m C M) (N : BlockChannel n E)
variable (e : E) (he : ‖e‖ = 1)

theorem CVQKD.Discrete.Tests.field_facts (K : ℕ) (x : Joint n (CanonicalCopy n)) :
    Integrable (P.field N e he K x) (sampleMeasure n m) ∧
    (∫ z, realTrace (P.field N e he K x z) ∂sampleMeasure n m) =
      retainedMass P.score (samplingMap C M)
        (recoveryChannel n K (toTC (photonTruncate K (sourceInput C M N))) e)
        (fixedEnsemble n K).unitary x := by sorry
