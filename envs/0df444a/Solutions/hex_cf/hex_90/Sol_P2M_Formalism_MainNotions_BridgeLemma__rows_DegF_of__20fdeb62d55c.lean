-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of__20fdeb62d55c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:35.129768+00:00
-- url     : https://prove2.me/submissions/5a8bb711-f9ac-4698-97e5-b010f76b8da1

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
import Theorems.hex_e9.hex_7f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KBoundF_of_ba50439c7df9
import Theorems.hex_9b.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of_2d09a5595743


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
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : rows_AmpF Fm C1) (hT : rows_TiesF Fm C1 X Y) :
    rows_DegF Fm C1 X Y := rows_DegF_of Fm C1 X Y hAdm hAmp hT (rows_KBoundF_of Fm C1 X Y hAdm)
end Formalism.MainNotions.BridgeLemma₂
