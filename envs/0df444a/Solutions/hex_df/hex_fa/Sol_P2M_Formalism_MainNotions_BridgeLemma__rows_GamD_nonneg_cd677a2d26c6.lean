-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_GamD_nonneg_cd677a2d26c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:32.354322+00:00
-- url     : https://prove2.me/submissions/5cbb3908-7417-4728-a70e-92777c7fffb5

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_6f.hex_b7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_CK_nonneg_50ce333a885f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (Ca C2 : ℝ) : 0 ≤ rows_GamD D large₂ Ca C2 := by
  unfold rows_GamD
  have h3 : 0 < GamS D large₂ := by unfold GamS; exact Real.exp_pos _
  have := rows_CK_nonneg D Ca
  positivity
end Formalism.MainNotions.BridgeLemma₂
