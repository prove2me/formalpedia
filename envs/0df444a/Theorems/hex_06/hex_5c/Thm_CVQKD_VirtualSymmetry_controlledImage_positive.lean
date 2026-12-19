-- Prove2me | Theorems.hex_06.hex_5c.Thm_CVQKD_VirtualSymmetry_controlledImage_positive
-- name    : CVQKD.VirtualSymmetry.controlledImage_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:03.910103+00:00
-- url     : https://prove2.me/theorems/065c84fa-36ca-5c53-9b65-ade9cec89b42
-- title:
--   controlled Image positive (VirtualSymmetry.ControlledTransport)
-- statement:
--   In the `CVQKD.VirtualSymmetry.ControlledTransport` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.VirtualSymmetry.controlledImage_positive`) establishes the formalized property **controlled Image positive** within the virtual Gaussian symmetrization and canonical physical-transport comparisons framework.
--
--   Module context: A finite-input positive trace-preserving map followed by the literal controlled honest-record change and flag discard. Every norm bound is derived from positivity and trace preservation in the actual trace norm.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.controlledImage_positive` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.VirtualSymmetry.controlledImage_positive (n : ℕ) (U : J → ModeUnitary n) (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E)) (hΦ : ∀ T, Positive T → Positive (Φ T)) {f : Outcome n × Outcome n → FiniteReference (I := I)} (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) : ∀ᵐ z ∂volume.prod volume, Positive (controlledImage n U Φ f z)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/ControlledTransport.lean#L96-L104

import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! A finite-input positive trace-preserving map followed by the literal
controlled honest-record change and flag discard. Every norm bound is derived
from positivity and trace preservation in the actual trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Invariant ContinuousLinearMap
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.VirtualSymmetry.controlledImage_positive (n : ℕ) (U : J → ModeUnitary n)
    (Φ : FiniteReference (I := I) →L[ℝ] HermitianTC (Blocks J E))
    (hΦ : ∀ T, Positive T → Positive (Φ T))
    {f : Outcome n × Outcome n → FiniteReference (I := I)}
    (hp : ∀ᵐ z ∂volume.prod volume, Positive (f z)) :
    ∀ᵐ z ∂volume.prod volume, Positive (controlledImage n U Φ f z) := by sorry
