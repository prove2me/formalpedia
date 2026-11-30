-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.crd_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:46.58213+00:00
-- url     : https://prove2.me/submissions/7a0b0e23-890f-4861-9cd3-fd3e27fc26bd

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_ad.hex_d0.Thm_Formalism_L2_SG_Pf_LocVolPrim_intEquiv_symm_coe
import Theorems.hex_05.hex_f1.Thm_Formalism_L2_SG_Pf_LocVolPrim_crd_smul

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
theorem _root_.solution (o : 𝓞 D.host.E) (y : (VS D).V) :
    crd X (o • y) = (intEquiv X.ιE).symm o • crd X y := by
  rw [algebra_compatible_smul D.host.E o y, crd_smul]
  funext i
  show X.ιE.symm (o : D.host.E) * crd X y i = (((intEquiv X.ιE).symm o : 𝓞 X.B.I.E) : X.B.I.E) * crd X y i
  rw [intEquiv_symm_coe]
end Formalism.L2.SG.Pf.LocVolPrim
