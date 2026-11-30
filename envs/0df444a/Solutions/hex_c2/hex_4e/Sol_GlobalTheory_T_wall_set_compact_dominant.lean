-- Prove2me | solution 1 for GlobalTheory.T.wall_set_compact_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:38.897491+00:00
-- url     : https://prove2.me/submissions/c61d4e2c-3d18-4144-87f9-a114384fe1ae

import Mathlib
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Theorems.hex_63.hex_24.Thm_GlobalTheory_FlagPoly_wallSet_compact_dom_interior


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (τ₀ : ι), 1 ≤ j → j < N → IsCompact (wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ)))) ∧ (∀ lam ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))), Dom lam) ∧ ∃ U : Set (ι → Fin N → ℝ), IsOpen U ∧ (∃ x ∈ U, GapZero j τ₀ x) ∧ ∀ x ∈ U, GapZero j τ₀ x → x ∈ wallSet j τ₀ (1 / (4 * (N : ℝ))) := by
  first | exact @GlobalTheory.FlagPoly.wallSet_compact_dom_interior | exact GlobalTheory.FlagPoly.wallSet_compact_dom_interior | (intros; apply GlobalTheory.FlagPoly.wallSet_compact_dom_interior <;> assumption)
end _root_.GlobalTheory.T
