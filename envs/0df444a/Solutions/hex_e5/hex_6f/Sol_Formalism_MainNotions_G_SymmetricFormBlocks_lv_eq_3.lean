-- Prove2me | solution 3 for Formalism.MainNotions.G.SymmetricFormBlocks.lv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:43.354967+00:00
-- url     : https://prove2.me/submissions/0a037ee8-a05e-45c2-b4b2-d87c69c06bda

import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
theorem solution (aTop : Fin X.s → ℕ) (aPlus : ℕ) (b : SegBlock X.s X.r) :
    lv C0 CE1 CE2 X aTop b = levels (gB C0 CE1 CE2 X aTop aPlus b) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold CE1; try unfold CE2; try unfold aTop; first | rfl | omega | ring | norm_num | simp_all | grind)
