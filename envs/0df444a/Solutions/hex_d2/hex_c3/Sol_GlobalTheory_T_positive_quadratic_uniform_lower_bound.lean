-- Prove2me | solution 1 for GlobalTheory.T.positive_quadratic_uniform_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:28.193519+00:00
-- url     : https://prove2.me/submissions/cc399ac7-2def-4188-b015-6c610559ced0

import Mathlib
import Definitions.hex_c4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticUniformLowerBound
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticUniformLowerBoundStatement
import Theorems.hex_2f.hex_e5.Thm_GlobalTheory_uniformLowerBound_quadraticLike
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (U Kc : Set (Fin d → ℂ)) (q : (Fin d → ℂ) → (Fin d → ℂ) → ℝ), IsCompact Kc → Kc ⊆ U → ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℂ) => q p.1 p.2) (U ×ˢ Set.univ) → (∀ z ∈ U, ∀ (t : ℝ) ξ, q z (t • ξ) = t ^ 2 * q z ξ) → (∀ z ∈ U, ∀ ξ, ξ ≠ 0 → 0 < q z ξ) → ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Kc, ∀ ξ, m * ‖ξ‖ ^ 2 ≤ q z ξ := by
  first | exact @GlobalTheory.uniformLowerBound_quadraticLike | exact GlobalTheory.uniformLowerBound_quadraticLike | (intros; apply GlobalTheory.uniformLowerBound_quadraticLike <;> assumption)
end _root_.GlobalTheory.T
