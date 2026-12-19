-- Prove2me | Theorems.hex_26.hex_3e.Thm_CVQKD_Energy_measurableSet_amplitudeBall
-- name    : CVQKD.Energy.measurableSet_amplitudeBall
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:25.155596+00:00
-- url     : https://prove2.me/theorems/263eee2a-c797-5097-84b2-81d8c29b74f5
-- title:
--   measurable Set amplitude Ball (Energy.BallEffect)
-- statement:
--   In the `CVQKD.Energy.BallEffect` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.measurableSet_amplitudeBall`) establishes the formalized property **measurable Set amplitude Ball** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: The actual bounded-ball integral of ordinary optical coherent projectors. Global POVM normalization is reused only in its proved weak form.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.measurableSet_amplitudeBall` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.measurableSet_amplitudeBall (R : ℝ) : MeasurableSet (amplitudeBall M R)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/BallEffect.lean#L15-L17

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture

noncomputable section
/-! The actual bounded-ball integral of ordinary optical coherent projectors.
Global POVM normalization is reused only in its proved weak form. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder ComplexConjugate
open MeasureTheory Set
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Operator
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem CVQKD.Energy.measurableSet_amplitudeBall (R : ℝ) : MeasurableSet (amplitudeBall M R) := by sorry
