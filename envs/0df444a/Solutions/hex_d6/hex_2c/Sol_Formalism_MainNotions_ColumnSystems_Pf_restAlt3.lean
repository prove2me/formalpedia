-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restAlt3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:27.926585+00:00
-- url     : https://prove2.me/submissions/b0781a4a-28cc-4015-a84f-4a4b125ee6e5

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Theorems.hex_82.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_ord_all
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
import Theorems.hex_e5.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) : RemainderSegmentBoundThird D := by
  apply TransportedAlt.of_explicit (fun _ => 1) (fun _ _ => 1) (fun Cc _ CE1 CE2 _ => T2 CE1 CE2 Cc 1)
  intro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc hCc hC0 _ h1 h2 _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5
  refine ⟨30, by norm_num, fun Ct hCt => ?_⟩
  intro X hD hI hc bs hK
  have St : Std C0 Cde CE1 CE2 1 X := std_of hCc hC0 h1 h2 le_rfl t1 t2 t3 t4 t5 hD hI hc
  exact ord_all St hCt bs hK
end Formalism.MainNotions.ColumnSystems.Pf
