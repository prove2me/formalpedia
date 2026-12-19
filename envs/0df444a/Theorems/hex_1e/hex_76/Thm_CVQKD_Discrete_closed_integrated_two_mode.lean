-- Prove2me | Theorems.hex_1e.hex_76.Thm_CVQKD_Discrete_closed_integrated_two_mode
-- name    : CVQKD.Discrete.closed_integrated_two_mode
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:00.790789+00:00
-- url     : https://prove2.me/theorems/1e76636d-c3b6-5bf1-9377-b63d7c625bc9
-- title:
--   closed integrated two mode (Discrete.Protocol.Boundary)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Boundary` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.closed_integrated_two_mode`) establishes the formalized property **closed integrated two mode** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: A zero Alice coefficient allows a Bob-only energy test. Its weight factors out of the existing unweighted frame estimate at each fixed Bob record.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 12 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.closed_integrated_two_mode` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.closed_integrated_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L) (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive) (ht : ∀ X, trace (Φ X) = trace X) (U : J → ModeUnitary n) (ψ : Joint n H) : Integrable (retainedDensity T L Φ U ψ) ∧ retainedMass T L Φ U ψ ≤ Real.exp (T.exponent s)...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Boundary.lean#L101-L124

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! A zero Alice coefficient allows a Bob-only energy test. Its weight factors
out of the existing unweighted frame estimate at each fixed Bob record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem CVQKD.Discrete.closed_integrated_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L)
    (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ X, X.val.IsPositive → (Φ X).val.IsPositive)
    (ht : ∀ X, trace (Φ X) = trace X)
    (U : J → ModeUnitary n) (ψ : Joint n H) :
    Integrable (retainedDensity T L Φ U ψ) ∧
      retainedMass T L Φ U ψ ≤ Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ := by sorry
