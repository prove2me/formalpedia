-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.hT_w_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:22:51.582156+00:00
-- url     : https://prove2.me/submissions/8a4266c1-fa01-4d39-a622-27fd3553774b

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Theorems.hex_58.hex_cd.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_hsw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
theorem _root_.solution {w : (VS D).V} (hw : InW X w) (a : Fin D.R.rS) : (VS D).hT w (X.eX a) = 0 := by
  rw [hsw, (hw a).1, star_zero]
end Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
