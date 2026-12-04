-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.Xq_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:40.620557+00:00
-- url     : https://prove2.me/submissions/668d82b7-0aeb-480c-b831-2ff9f100f615

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Theorems.hex_53.hex_59.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_hfe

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
variable {X} {u : D.what₂.Word} {n : (VS D).V ≃ₗ[D.host.E] (VS D).V}
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
theorem _root_.solution (hn : NFl X u n) (b a : Fin D.R.rS) :
    Xq X n b a = (VS D).hT (X.fY b) (n (X.eX a) - X.eX a) + if b = a then 1 else 0 := by
  rw [map_sub, hfe, sub_add_cancel]; rfl
end Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
