-- Prove2me | Theorems.hex_0a.hex_5f.Thm_CVQKD_Discrete_readout_tail
-- name    : CVQKD.Discrete.readout_tail
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:24.238238+00:00
-- url     : https://prove2.me/theorems/0a5f84be-dd1f-5544-9547-3a392a69c3ca
-- title:
--   readout tail (Discrete.Protocol.Readout)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Readout` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.readout_tail`) establishes the formalized property **readout tail** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 13, importing 14 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.readout_tail` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.readout_tail {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0) (hL : T.DiskBound s L) (K : ℕ) (ψ : Joint n E) : (∫⁻ z, ENNReal.ofReal (‖readout T L z ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ)‖^2) ∂sampleMeasure n m) ≤ ENNReal.ofReal (cutoffCharge n K s (T.exponent s) * ‖ψ‖^2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Readout.lean#L75-L83

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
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

theorem CVQKD.Discrete.readout_tail {s : ℝ} (hs : 0 ≤ s) (hh : T.h = 1) (ha : T.a = 0)
    (hL : T.DiskBound s L) (K : ℕ) (ψ : Joint n E) :
    (∫⁻ z, ENNReal.ofReal
      (‖readout T L z ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ)‖^2)
      ∂sampleMeasure n m) ≤ ENNReal.ofReal (cutoffCharge n K s (T.exponent s) * ‖ψ‖^2) := by sorry
