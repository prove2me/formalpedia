-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LsNc5.kapInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:57:17.313658+00:00
-- url     : https://prove2.me/submissions/c03ebcd2-7cc6-4726-bbe4-1e227a3470be

import Mathlib
import Definitions.hex_dc.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameZZEqNegT
import Definitions.hex_0e.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_KapEqParts
import Theorems.hex_27.hex_1d.Thm_Formalism_L2_SG_Pf_LsNc5_inj_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.LsNc5
theorem _root_.solution : KapInj := by
  intro D X u s hs s' hs' hk
  funext v
  exact Subtype.ext (Units.ext (inj_at X u v hs hs' hk))
end Formalism.L2.SG.Pf.LsNc5
