-- Prove2me | Theorems.hex_0b.hex_d8.Thm_CVQKD_Components_twoModeThermalOperator_coherent
-- name    : CVQKD.Components.twoModeThermalOperator_coherent
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:24.382145+00:00
-- url     : https://prove2.me/theorems/0bd8f231-245e-55e5-a400-7f6cc4209a0b
-- title:
--   two Mode Thermal Operator coherent (Components.TwoModeThermal)
-- statement:
--   In the `CVQKD.Components.TwoModeThermal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.twoModeThermalOperator_coherent`) establishes the following result: A full vector identity, not merely a diagonal coherent kernel.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.twoModeThermalOperator_coherent` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.twoModeThermalOperator_coherent {r₁ r₂ : ℝ} (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (u : ℂ × ℂ) : operator (twoModeThermalOperator r₁ r₂) (twoModeCoherent u) = twoModeThermalCoherentFactor r₁ r₂ u • twoModeCoherent (twoModeThermalScale r₁ r₂ u)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/TwoModeThermal.lean#L148-L159

import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The literal full two-mode thermal diagonal and its coherent-vector action.
All series converge in the existing genuine trace norm, including zero ratios. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem CVQKD.Components.twoModeThermalOperator_coherent {r₁ r₂ : ℝ}
    (h₁₀ : 0 ≤ r₁) (h₁₁ : r₁ < 1) (h₂₀ : 0 ≤ r₂) (h₂₁ : r₂ < 1) (u : ℂ × ℂ) :
    operator (twoModeThermalOperator r₁ r₂) (twoModeCoherent u) =
      twoModeThermalCoherentFactor r₁ r₂ u •
        twoModeCoherent (twoModeThermalScale r₁ r₂ u) := by sorry
