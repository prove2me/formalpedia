-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LsNc5.aMat_entry_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:47:16.343381+00:00
-- url     : https://prove2.me/submissions/790a50f4-30f9-46d1-becd-94eea4719095

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Theorems.hex_64.hex_59.Thm_Formalism_L2_SG_Pf_LsNc5_hJ_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LsNc5
theorem _root_.solution (v : InfinitePlace X.B.I.F) (b a : Fin D.R.rS) :
    Continuous fun s => aMat X v s b a :=
  hJ_continuous X v (fV X v b) (fV X v a)
end Formalism.L2.SG.Pf.LsNc5
