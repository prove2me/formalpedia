-- Prove2me | Theorems.hex_34.hex_95.Thm_CVQKD_VirtualSymmetry_controlledImage_marginal_le
-- name    : CVQKD.VirtualSymmetry.controlledImage_marginal_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:47.826804+00:00
-- url     : https://prove2.me/theorems/3495aac0-7c5f-5c85-bfe9-386a6b8e54fb
-- title:
--   controlled Image marginal le (VirtualSymmetry.ControlledTransportMarginal)
-- statement:
--   In the `CVQKD.VirtualSymmetry.ControlledTransportMarginal` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.controlledImage_marginal_le`) establishes the following result: Operator-order transport for the actual X marginal. The reference may have arbitrary component-correlated flag blocks; only its Y invariance is used.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 11 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.controlledImage_marginal_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.controlledImage_marginal_le (n : ℕ) (U : J → ModeUnitary n) (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) (hΦ : ∀ T, Positive T → Positive (Φ T)) (hc : ∀ T, FlagDiagonal (toTC (Φ T))) {w : Outcome n × Outcome n → FiniteReference (I := I)} (hw : Integrable w (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (w z)) (r : Outcome n → FiniteReference (I := I)) ...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/ControlledTransportMarginal.lean#L59-L109

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The genuine continuous X marginal after controlled flag transport.
The proof changes both honest records on each flag, transports the operator
order through positive finite-input maps, and uses isotropy of the Gaussian
reference. Individual reference blocks are never normalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option maxHeartbeats 800000

theorem CVQKD.VirtualSymmetry.controlledImage_marginal_le (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    (hc : ∀ T, FlagDiagonal (toTC (Φ T)))
    {w : Outcome n × Outcome n → FiniteReference (I := I)}
    (hw : Integrable w (volume.prod volume)) (hp : ∀ᵐ z ∂volume.prod volume, Positive (w z))
    (r : Outcome n → FiniteReference (I := I))
    (hr : ∀ j y, r (outcomeAction n (U j) y) = r y) (d : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (∫ x, w (x,y) ∂volume) ≤ d • operator (r y)) :
    ∀ᵐ y ∂volume, operator (densityIntegral (fun x => controlledImage n U Φ w (x,y)) volume) ≤
      d • operator (discardedMap Φ (r y)) := by sorry
