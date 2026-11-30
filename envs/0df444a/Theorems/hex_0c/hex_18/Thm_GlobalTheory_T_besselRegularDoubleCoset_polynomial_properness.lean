-- Prove2me | Theorems.hex_0c.hex_18.Thm_GlobalTheory_T_besselRegularDoubleCoset_polynomial_properness
-- name    : GlobalTheory.T.besselRegularDoubleCoset_polynomial_properness
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:08.939628+00:00
-- url     : https://prove2.me/theorems/0c186a77-1e51-5658-a06e-f86a131d4963
-- title:
--   T: bessel Regular Double Coset polynomial properness
-- statement:
--   The T construction uses the bessel Regular Double Coset polynomial properness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRegularDoubleCosetPolynomialPropernessStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRegularDoubleCosetPolynomialPropernessStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRegularDoubleCosetPolynomialProperness
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_8c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRegularDoubleCosetPolynomialPropernessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselRegularDoubleCoset_polynomial_properness : ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (C : Set (Mat k r)), inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → IsCompact C → C ⊆ Greg k r z z' → ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ γ ∈ C, ∀ s ∈ Sset k r z, ∀ s' ∈ Sset k r z', max (opn s) (opn s') ≤ C0 * opn (s * γ * s'⁻¹) ^ (2 * (r ^ 2 + r + 1)) := by sorry
