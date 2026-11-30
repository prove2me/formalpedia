-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.delPol_mul_invForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:27.325567+00:00
-- url     : https://prove2.me/submissions/7893f8bb-dc48-4352-842e-d6e1c062500b

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Theorems.hex_12.hex_58.Thm_GlobalTheory_FlagPoly_DiscLin_rename_swapAt_delPol
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_FlagPoly_DiscLin_rename_swapAt_invForm
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_FlagPoly_DiscLin_invForm_isHomogeneous
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_FlagPoly_DiscLin_delPol_isHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.DiscLin
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (al be : ι → ℝ) :
    AntiL j (delPol ι N * invForm j al be) ∧
      (delPol ι N * invForm (N := N) j al be).IsHomogeneous (dimFl ι N + 1) := by
  refine ⟨fun τ a b h1 h2 => ?_, delPol_isHomogeneous.mul (invForm_isHomogeneous j al be)⟩
  have hab : a ≠ b := fun h => by rw [h] at h1; omega
  rw [map_mul, rename_swapAt_delPol τ a b hab, rename_swapAt_invForm j al be τ a b h1 h2, neg_mul]
end GlobalTheory.FlagPoly.DiscLin
