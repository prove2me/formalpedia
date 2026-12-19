-- Prove2me | Theorems.hex_2e.hex_03.Thm_CVQKD_Amplitude_alignedField_lifting
-- name    : CVQKD.Amplitude.alignedField_lifting
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:06.560729+00:00
-- url     : https://prove2.me/theorems/2e03d422-aa37-5799-9d87-8efd0e885d03
-- title:
--   aligned Field lifting (Amplitude.Lifting)
-- statement:
--   In the `CVQKD.Amplitude.Lifting` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.alignedField_lifting`) establishes the following result: The synthesized field is formed in the full Hilbert space, then rescaled by one number. The real field is unchanged and may be subnormalised or zero.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 6 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.alignedField_lifting` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.alignedField_lifting [SFinite μ] [SFinite ν] {a : X → ℂ} {v w : X × Y → H} {v₀ : Y → H} {c ε : ℝ} (hc : 0 ≤ c) (ha : MemLp a 2 μ) (hac : (∫ x, ‖a x‖ ^ 2 ∂μ) ≤ c) (hv : MemLp v 2 (μ.prod ν)) (hw : MemLp w 2 (μ.prod ν)) (hv₀ : MemLp v₀ 2 ν) (heq : synthesis a v μ =ᵐ[ν] v₀) (hvm : (∫ y, ‖v₀ y‖ ^ 2 ∂ν) ≤ 1) (herr : (∫ z, ‖v z - w z‖ ^ 2 ∂μ.prod ν) ≤ ε) : ∃ w₀ : Y → H, MemLp w₀ 2 ν ∧ (∫ y, ‖w₀ y...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Lifting.lean#L25-L74

import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
/-! Aligned-field lifting with one global radial mass correction. This is
a reusable analytic lemma; the Gaussian application constructs its fields. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem CVQKD.Amplitude.alignedField_lifting [SFinite μ] [SFinite ν]
    {a : X → ℂ} {v w : X × Y → H} {v₀ : Y → H} {c ε : ℝ}
    (hc : 0 ≤ c) (ha : MemLp a 2 μ)
    (hac : (∫ x, ‖a x‖ ^ 2 ∂μ) ≤ c)
    (hv : MemLp v 2 (μ.prod ν)) (hw : MemLp w 2 (μ.prod ν))
    (hv₀ : MemLp v₀ 2 ν) (heq : synthesis a v μ =ᵐ[ν] v₀)
    (hvm : (∫ y, ‖v₀ y‖ ^ 2 ∂ν) ≤ 1)
    (herr : (∫ z, ‖v z - w z‖ ^ 2 ∂μ.prod ν) ≤ ε) :
    ∃ w₀ : Y → H,
      MemLp w₀ 2 ν ∧ (∫ y, ‖w₀ y‖ ^ 2 ∂ν) ≤ 1 ∧
      (∫ y, ‖v₀ y - w₀ y‖ ^ 2 ∂ν) ≤ c * ε ∧
      Integrable (fun y => ‖rankOneHermitian (v₀ y) - rankOneHermitian (w₀ y)‖) ν ∧
      (∫ y, ‖rankOneHermitian (v₀ y) - rankOneHermitian (w₀ y)‖ ∂ν) ≤
        2 * Real.sqrt (c * ε) ∧
      (∀ᵐ y ∂ν, operator (rankOneHermitian (w₀ y)) ≤
        c • operator (densityIntegral (fun x => rankOneHermitian (w (x,y))) μ)) ∧
      (∀ y, (∀ x, w (x,y) = 0) → w₀ y = 0) := by sorry
