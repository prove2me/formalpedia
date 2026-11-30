-- Prove2me | solution 1 for GlobalTheory.FlagPoly.isCompact_wallSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:55.657247+00:00
-- url     : https://prove2.me/submissions/6efb6717-9fdc-48ca-9d05-83d0e00ba1b9

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
import Theorems.hex_f7.hex_ec.Thm_GlobalTheory_FlagPoly_isClosed_wallSet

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
theorem _root_.solution (j : ℕ) (τ₀ : ι) (c : ℝ) : IsCompact (wallSet (N := N) j τ₀ c) := by
  have h : IsCompact (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : Fin N =>
      Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h.of_isClosed_subset (isClosed_wallSet j τ₀ c) ?_
  intro x hx τ _ i _
  exact abs_le.mp (hx.1 τ i)
end GlobalTheory.FlagPoly
