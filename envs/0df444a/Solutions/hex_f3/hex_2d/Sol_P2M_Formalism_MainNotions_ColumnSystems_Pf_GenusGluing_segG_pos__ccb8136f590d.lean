-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_segG_pos__ccb8136f590d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:21.24475+00:00
-- url     : https://prove2.me/submissions/199a215c-16bd-49f3-b92b-561e759d1171

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution : 0 < segG X.TT j := by
  unfold segG
  split_ifs with h
  · exact lt_of_le_of_lt (Nat.zero_le _) (segStart X.TT j).isLt
  · omega
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
