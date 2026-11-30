-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.cm_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:34.317643+00:00
-- url     : https://prove2.me/submissions/15a3aa71-c480-4cfd-a80b-edf4286784c8

import Definitions.hex_e4.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LettersExt
import Definitions.hex_56.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DimYOvr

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
theorem _root_.solution (dl : DCl X) (x : Lv C0 CE1 CE2 X) (i : Fin (X.S C0 CE1 CE2).t) {v v' : ℕ} (h : v ≤ v') :
    cm C0 CE1 CE2 X dl x i v ≤ cm C0 CE1 CE2 X dl x i v' := by
  unfold cm
  exact Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le_sub_right h _)) _
end Formalism.MainNotions.G.SymmetricFormBlocks
