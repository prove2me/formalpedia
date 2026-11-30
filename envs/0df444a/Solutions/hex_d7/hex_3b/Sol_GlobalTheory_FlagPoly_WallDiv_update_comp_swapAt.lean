-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.update_comp_swapAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:24.479743+00:00
-- url     : https://prove2.me/submissions/4a7ae38e-c0a4-48dd-bd9b-35252a40ad3e

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution (τ : ι) (a b : Fin N) :
    Function.update id (τ, a) (τ, b) ∘ swapAt τ a b = Function.update id (τ, a) (τ, b) := by
  funext ⟨t, i⟩
  by_cases h : t = τ
  · subst h
    simp only [swapAt, Function.comp, if_true, Function.update_apply, Prod.mk.injEq, true_and, id]
    simp only [Equiv.swap_apply_def]
    grind
  · simp [swapAt, h, Function.update_apply]
end GlobalTheory.FlagPoly.WallDiv
