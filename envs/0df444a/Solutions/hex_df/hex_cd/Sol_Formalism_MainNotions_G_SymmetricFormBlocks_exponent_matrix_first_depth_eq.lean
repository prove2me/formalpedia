-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.exponent_matrix_first_depth_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:24.995689+00:00
-- url     : https://prove2.me/submissions/6be2615c-5818-4afb-94ac-f8745971f073

import Definitions.hex_56.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DimYOvr
import Definitions.hex_3b.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExponentMatrixFirstDepthEq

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
variable {C0 CE1 CE2 X}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (dl : DCl X) (a : Fin X.s → ℕ) (b : SegBlock X.s X.r) (x : Lv C0 CE1 CE2 X) :
    (XMof C0 CE1 CE2 X dl a b x).D1 = D1r C0 CE1 CE2 X 1 := by
  show ((X.S C0 CE1 CE2).t : ℝ) * (X.L.Y * kapS X + kapS X) + kapS X = _
  unfold D1r
  rw [one_mul]
end Formalism.MainNotions.G.SymmetricFormBlocks
