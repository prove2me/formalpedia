-- Prove2me | Theorems.hex_1f.hex_e0.Thm_CVQKD_Parallel_Reconciliation_selectedDensity_marginal_le
-- name    : CVQKD.Parallel.Reconciliation.selectedDensity_marginal_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:25.105244+00:00
-- url     : https://prove2.me/theorems/1fe02297-21cd-50df-94bf-ce69b6ec1a24
-- title:
--   selected Density marginal le (Parallel.Reconciliation.PrehashIntegral)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashIntegral` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.selectedDensity_marginal_le`) establishes the following result: Every selected marginal block is a positive suboperator of its original block. Alice's continuous record is integrated only after the selection.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 8 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.selectedDensity_marginal_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.selectedDensity_marginal_le {a : X → ℝ} {f : X → HermitianTC E} (ha : AEStronglyMeasurable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x) (ha1 : ∀ᵐ x ∂μ, a x ≤ 1) (hf : Integrable f μ) (hfp : ∀ᵐ x ∂μ, Positive (f x)) : operator (densityIntegral (selectedDensity a f) μ) ≤ operator (densityIntegral f μ)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashIntegral.lean#L79-L91

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! Actual positive trace-class integration for the reconciliation interface.
The norm is the existing Hermitian trace norm. No completeness of the
infinite-dimensional trace-class type and no finite Eve dimension are assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.Parallel.Reconciliation.selectedDensity_marginal_le {a : X → ℝ} {f : X → HermitianTC E}
    (ha : AEStronglyMeasurable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x)
    (ha1 : ∀ᵐ x ∂μ, a x ≤ 1) (hf : Integrable f μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) :
    operator (densityIntegral (selectedDensity a f) μ) ≤ operator (densityIntegral f μ) := by sorry
