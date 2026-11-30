-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.delPol_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:38.832523+00:00
-- url     : https://prove2.me/submissions/a2d92021-628f-47e4-ac51-9a4ddad24f43

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_4a.hex_c1.Thm_P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_eq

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
theorem _root_.solution : delPol ι N ≠ 0 := by
  rw [delPol_eq]
  simp only [Finset.prod_ne_zero_iff]
  intro τ _ a _ b hb
  exact sub_ne_zero' (by simp [(Finset.mem_Ioi.1 hb).ne])
end GlobalTheory.FlagPoly.WallDiv
