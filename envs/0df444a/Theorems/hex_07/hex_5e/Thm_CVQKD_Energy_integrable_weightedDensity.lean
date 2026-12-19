-- Prove2me | Theorems.hex_07.hex_5e.Thm_CVQKD_Energy_integrable_weightedDensity
-- name    : CVQKD.Energy.integrable_weightedDensity
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:51.840029+00:00
-- url     : https://prove2.me/theorems/075e60c8-e8cb-5344-8515-da59e8359c80
-- title:
--   integrable weighted Density (Energy.OpticalDensity)
-- statement:
--   In the `CVQKD.Energy.OpticalDensity` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.integrable_weightedDensity`) establishes the formalized property **integrable weighted Density** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: Generic finite-mode optical output fields, with arbitrary separable Eve. The actual optical bra and its full retained resolution are reused. Weighted fields use ordinary volume and the fixed coefficient from Energy.Definitions.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 9 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.integrable_weightedDensity` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.integrable_weightedDensity {a : Amplitudes M → ℝ} (ha : Measurable a) (hb : ∀ α, 0 ≤ a α ∧ a α ≤ 1) (ρ : HermitianTC (EveSpace (Occupation M) E)) : Integrable (weightedDensity M a ρ) volume`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/OpticalDensity.lean#L134-L144

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Generic finite-mode optical output fields, with arbitrary separable Eve.
The actual optical bra and its full retained resolution are reused. Weighted
fields use ordinary volume and the fixed coefficient from Energy.Definitions. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem CVQKD.Energy.integrable_weightedDensity {a : Amplitudes M → ℝ} (ha : Measurable a)
    (hb : ∀ α, 0 ≤ a α ∧ a α ≤ 1) (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    Integrable (weightedDensity M a ρ) volume := by sorry
