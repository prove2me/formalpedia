-- Prove2me | Theorems.hex_0b.hex_15.Thm_CVQKD_Discrete_output_canonical
-- name    : CVQKD.Discrete.output_canonical
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:53:56.407801+00:00
-- url     : https://prove2.me/theorems/0b15b88a-72e7-55d4-bdfe-26e521cf31ed
-- title:
--   output canonical (Discrete.Protocol.FlagMass)
-- statement:
--   In the `CVQKD.Discrete.Protocol.FlagMass` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.output_canonical`) establishes the formalized property **output canonical** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 13 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.output_canonical` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.output_canonical (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ) (e : E) (he : ‖e‖ = 1) : outputField T L (recoveryInstrument K hp e he) (fixedEnsemble n K).unitary (canonicalInput n K (toTC (photonTruncate K ρ))) = fun z => readDensity T L z (photonTruncate K ρ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/FlagMass.lean#L65-L79

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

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
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem CVQKD.Discrete.output_canonical (K : ℕ) {ρ : HermitianTC (Joint n E)} (hp : Positive ρ)
    (e : E) (he : ‖e‖ = 1) :
    outputField T L (recoveryInstrument K hp e he) (fixedEnsemble n K).unitary
      (canonicalInput n K (toTC (photonTruncate K ρ))) =
      fun z => readDensity T L z (photonTruncate K ρ) := by sorry
