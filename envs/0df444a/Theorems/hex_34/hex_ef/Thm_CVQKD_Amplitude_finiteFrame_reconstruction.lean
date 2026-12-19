-- Prove2me | Theorems.hex_34.hex_ef.Thm_CVQKD_Amplitude_finiteFrame_reconstruction
-- name    : CVQKD.Amplitude.finiteFrame_reconstruction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.049986+00:00
-- url     : https://prove2.me/theorems/34ef5211-d2aa-5e66-9b36-4442fa98f020
-- title:
--   finite Frame reconstruction (Amplitude.FiniteFrame)
-- statement:
--   In the `CVQKD.Amplitude.FiniteFrame` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.finiteFrame_reconstruction`) establishes the following result: Exact ambient coherent reconstruction and coefficient energy for a finite reducing frame. The same inverse image handles zero/subnormalised input.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 1 definition bundle and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.finiteFrame_reconstruction` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.finiteFrame_reconstruction [IsFiniteMeasure μ] (S : Submodule ℂ H) [FiniteDimensional ℂ S] (φ : X → H) (hm : AEStronglyMeasurable φ μ) (hn : ∀ᵐ x ∂μ, ‖φ x‖ = 1) (τ : H →L[ℂ] H) (hτ : τ = ∫ x, InnerProductSpace.rankOne ℂ (φ x) (φ x) ∂μ) {c : ℝ} (hc : 0 < c) (hcomm : τ ∘L S.starProjection = S.starProjection ∘L τ) (hdom : S.starProjection ≤ c • τ) {ψ : H} (hψ : ψ ∈ S) : ∃ h : H, h ∈ S ∧ τ h = ...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/FiniteFrame.lean#L66-L99

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
/-! Finite reducing-subspace reconstruction. No inverse is taken on the
ambient Hilbert space; coefficients are complex and vectors are not normalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter ContinuousLinearMap
open CVQKD
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}

theorem CVQKD.Amplitude.finiteFrame_reconstruction [IsFiniteMeasure μ]
    (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (φ : X → H) (hm : AEStronglyMeasurable φ μ)
    (hn : ∀ᵐ x ∂μ, ‖φ x‖ = 1) (τ : H →L[ℂ] H)
    (hτ : τ = ∫ x, InnerProductSpace.rankOne ℂ (φ x) (φ x) ∂μ)
    {c : ℝ} (hc : 0 < c)
    (hcomm : τ ∘L S.starProjection = S.starProjection ∘L τ)
    (hdom : S.starProjection ≤ c • τ) {ψ : H} (hψ : ψ ∈ S) :
    ∃ h : H, h ∈ S ∧ τ h = ψ ∧ ‖h‖ ≤ c * ‖ψ‖ ∧
      Integrable (fun x => inner ℂ (φ x) h) μ ∧
      Integrable (fun x => ‖inner ℂ (φ x) h‖ ^ 2) μ ∧
      Integrable (fun x => inner ℂ (φ x) h • φ x) μ ∧
      (∫ x, inner ℂ (φ x) h • φ x ∂μ) = ψ ∧
      (∫ x, ‖inner ℂ (φ x) h‖ ^ 2 ∂μ) = (inner ℂ h (τ h)).re ∧
      (∫ x, ‖inner ℂ (φ x) h‖ ^ 2 ∂μ) ≤ c * ‖ψ‖ ^ 2 := by sorry
