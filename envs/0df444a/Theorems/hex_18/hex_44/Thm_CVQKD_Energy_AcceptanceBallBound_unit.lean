-- Prove2me | Theorems.hex_18.hex_44.Thm_CVQKD_Energy_AcceptanceBallBound_unit
-- name    : CVQKD.Energy.AcceptanceBallBound.unit
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:17.664955+00:00
-- url     : https://prove2.me/theorems/1844436f-172e-57e6-bbad-35b51d8ef775
-- title:
--   unit (Energy.AcceptedMass)
-- statement:
--   In the `CVQKD.Energy.AcceptedMass` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.AcceptanceBallBound.unit`) establishes the formalized property **unit** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: Accepted masses for an arbitrary measurable weight bounded by the observed ball. No invariance assumption is needed. The high mass uses the actual retained optical estimate; the input trace is preserved in the bound.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.AcceptanceBallBound.unit` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.AcceptanceBallBound.unit {R : ℝ} {a : Amplitudes M → ℝ} (hb : AcceptanceBallBound M R a) (α : Amplitudes M) : 0 ≤ a α ∧ a α ≤ 1`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/AcceptedMass.lean#L15-L18

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

noncomputable section
/-! Accepted masses for an arbitrary measurable weight bounded by the observed
ball. No invariance assumption is needed. The high mass uses the actual
retained optical estimate; the input trace is preserved in the bound. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M : Type*} [Fintype M]

theorem CVQKD.Energy.AcceptanceBallBound.unit {R : ℝ} {a : Amplitudes M → ℝ}
    (hb : AcceptanceBallBound M R a) (α : Amplitudes M) : 0 ≤ a α ∧ a α ≤ 1 := by sorry
