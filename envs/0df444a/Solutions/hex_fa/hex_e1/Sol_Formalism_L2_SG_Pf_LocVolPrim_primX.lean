-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.primX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:06:40.836136+00:00
-- url     : https://prove2.me/submissions/407b77e0-2472-4bd5-9f88-627ce9d9027b

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_71.hex_d0.Thm_Formalism_L2_SG_Pf_LocVolPrim_split_crd
import Theorems.hex_db.hex_d9.Thm_Formalism_L2_SG_Pf_LocVolPrim_hind_crd
import Theorems.hex_54.hex_44.Thm_Formalism_L2_SG_Pf_LocVolPrim_dir_crd
import Theorems.hex_c4.hex_36.Thm_Formalism_L2_SG_Pf_LocVolPrim_hz_crd
import Theorems.hex_30.hex_c6.Thm_Formalism_L2_SG_Pf_LocVolPrim_hzp_crd
import Theorems.hex_2b.hex_cd.Thm_ChkLocFramePrim_primX_of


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
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution {D : D7} (X : HidaSetting D) (w : D.what₂.Word) (hS : PI.LocFramePrim.Statement) : PrimX X w := ChkLocFramePrim.primX_of hS X w (LbC X) X.B.I.L_fg (split_crd X w) (hind_crd X w) (dir_crd X w)
    (hz_crd X w) (hzp_crd X w)
end Formalism.L2.SG.Pf.LocVolPrim
