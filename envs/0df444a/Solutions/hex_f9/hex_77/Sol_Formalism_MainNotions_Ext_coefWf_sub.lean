-- Prove2me | solution 1 for Formalism.MainNotions.Ext.coefWf_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:26.422246+00:00
-- url     : https://prove2.me/submissions/bee42520-3129-4b1b-9217-2dfb5074d21e

import Definitions.hex_95.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AddPtW
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Definitions.hex_87.hex_35.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ReadWHolds
import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
import Theorems.hex_23.hex_cb.Thm_Formalism_MainNotions_Ext_coefWfRing_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.MainNotions.Ext
theorem _root_.solution {σ : Type} {f g : MvPowerSeries σ ℂ_[p]} (hf : CoefWf f) (hg : CoefWf g) : CoefWf (f - g) := (coefWfRing_holds p σ f g hf hg).2.1
end Formalism.MainNotions.Ext
