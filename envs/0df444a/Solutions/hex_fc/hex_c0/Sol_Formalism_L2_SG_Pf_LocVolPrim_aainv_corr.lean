-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.aainv_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:33.693164+00:00
-- url     : https://prove2.me/submissions/6a273472-cd03-49fa-92c4-c397e355c5cb

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_inv
import Theorems.hex_ee.hex_80.Thm_Formalism_L2_SG_Pf_LocVolPrim_ddS_ne
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_SG_Pf_LocVolPrim_ddE_ne
import Theorems.hex_fc.hex_5f.Thm_Formalism_L2_SG_Pf_LocVolPrim_aa_corr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution (a : Fin D.R.rS) :
    CorrFI X.ιE (PI.LocFramePrim.ddE X.B.I.F ^ (-((D.R.rS : ℤ) - (a : ℕ))))⁻¹ (aaD D a)⁻¹ := corr_inv _ (aa_corr X a) (zpow_ne_zero _ (ddE_ne X)) (zpow_ne_zero _ (ddS_ne D))
end Formalism.L2.SG.Pf.LocVolPrim
