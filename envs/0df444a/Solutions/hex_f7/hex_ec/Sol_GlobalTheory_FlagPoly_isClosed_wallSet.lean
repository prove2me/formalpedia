-- Prove2me | solution 1 for GlobalTheory.FlagPoly.isClosed_wallSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:48.385222+00:00
-- url     : https://prove2.me/submissions/737ea9d9-91fc-4b4c-8b8c-48a8f5b70d10

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
variable {ι : Type} {N : ℕ}
namespace GlobalTheory.FlagPoly
theorem _root_.solution (j : ℕ) (τ₀ : ι) (c : ℝ) : IsClosed (wallSet (N := N) j τ₀ c) := by
  unfold wallSet GapZero
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun τ => isClosed_iInter fun i =>
      isClosed_le (by fun_prop) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun τ => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
end GlobalTheory.FlagPoly
