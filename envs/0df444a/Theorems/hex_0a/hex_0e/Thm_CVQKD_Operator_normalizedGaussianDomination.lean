-- Prove2me | Theorems.hex_0a.hex_0e.Thm_CVQKD_Operator_normalizedGaussianDomination
-- name    : CVQKD.Operator.normalizedGaussianDomination
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:25.18738+00:00
-- url     : https://prove2.me/theorems/0a0e818d-9ad3-5bd4-852e-2aa5f0766b94
-- title:
--   normalized Gaussian Domination (Operator.FiniteEnergy)
-- statement:
--   In the `CVQKD.Operator.FiniteEnergy` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Operator.normalizedGaussianDomination`) establishes the following result: Probability normalization preserves the original full coherent family; the consistency bound uses the actual pair-cutoff rank, with no rank formula assumed.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 15 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.normalizedGaussianDomination` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Operator.normalizedGaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) : IsProbabilityMeasure (normalizedMeasure n η) ∧ Integrable (coherentRankOne n) (normalizedMeasure n η) ∧ normalizedOperator n η = ∫ A, coherentRankOne n A ∂normalizedMeasure n η ∧ 0 ≤ normalizedOperator n η ∧ positiveOperatorTrace (normalizedOperator n η) = 1 ∧ pairCut...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Operator/FiniteEnergy.lean#L84-L99

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
/-! Unconditional finite-energy domination for the actual pair cutoff and the
FULL normalized coherent family. Every radial, projected-resolution, trace and
truncated-block premise is discharged by the imported proved results. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.normalizedGaussianDomination (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    IsProbabilityMeasure (normalizedMeasure n η) ∧
    Integrable (coherentRankOne n) (normalizedMeasure n η) ∧
    normalizedOperator n η = ∫ A, coherentRankOne n A ∂normalizedMeasure n η ∧
    0 ≤ normalizedOperator n η ∧
    positiveOperatorTrace (normalizedOperator n η) = 1 ∧
    pairCutoffProjection n K ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η ∧
    (Module.finrank ℂ (pairCutoff n K) : ℝ) ≤
      normalizingMass n η / (1 - errorBound n K η) := by sorry
