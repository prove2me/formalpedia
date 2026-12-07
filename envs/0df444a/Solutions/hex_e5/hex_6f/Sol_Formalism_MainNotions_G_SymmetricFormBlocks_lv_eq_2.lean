-- Prove2me | solution 2 for Formalism.MainNotions.G.SymmetricFormBlocks.lv_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:15:35.668818+00:00
-- url     : https://prove2.me/submissions/417a7927-10d3-4af2-9a4e-8fc5a4a41e9f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
