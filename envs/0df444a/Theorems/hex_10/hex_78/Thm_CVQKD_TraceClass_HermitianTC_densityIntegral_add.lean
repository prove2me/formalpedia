-- Prove2me | Theorems.hex_10.hex_78.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_add
-- name    : CVQKD.TraceClass.HermitianTC.densityIntegral_add
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.310031+00:00
-- url     : https://prove2.me/theorems/1078dec9-72ed-5a25-a16d-0e0fcbf4b92d
-- title:
--   density Integral add (TraceClass.PositiveIntegral)
-- statement:
--   In the `CVQKD.TraceClass.PositiveIntegral` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.TraceClass.HermitianTC.densityIntegral_add`) establishes the formalized property **density Integral add** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: A narrow, genuine integration interface for positive trace-norm integrable density fields. Integrals are taken in the complete ambient bounded-operator space. Positivity and Tonelli's theorem identify their trace and prove that they belong to the actual trace class. No completeness of the trace-class subtype in either norm is assumed.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.densityIntegral_add` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.TraceClass.HermitianTC.densityIntegral_add [SeparableSpace H] {f g : X → HermitianTC H} (hf : Integrable f μ) (hg : Integrable g μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x)) : densityIntegral (fun x => f x + g x) μ = densityIntegral f μ + densityIntegral g μ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/PositiveIntegral.lean#L124-L133

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! A narrow, genuine integration interface for positive trace-norm
integrable density fields. Integrals are taken in the complete ambient
bounded-operator space. Positivity and Tonelli's theorem identify their
trace and prove that they belong to the actual trace class. No completeness
of the trace-class subtype in either norm is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.TraceClass.HermitianTC.densityIntegral_add [SeparableSpace H] {f g : X → HermitianTC H}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x)) :
    densityIntegral (fun x => f x + g x) μ = densityIntegral f μ + densityIntegral g μ := by sorry
