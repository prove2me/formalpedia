-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.aa_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:05:30.834758+00:00
-- url     : https://prove2.me/submissions/f6f13d7b-e3e0-453c-aa7c-4e0320341250

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_d1.hex_8f.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_zpow_neg
import Theorems.hex_ee.hex_80.Thm_Formalism_L2_SG_Pf_LocVolPrim_ddS_ne
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_SG_Pf_LocVolPrim_ddE_ne
import Theorems.hex_c3.hex_ac.Thm_Formalism_L2_SG_Pf_LocVolPrim_dd_corr
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
    CorrFI X.ιE (PI.LocFramePrim.ddE X.B.I.F ^ (-((D.R.rS : ℤ) - (a : ℕ)))) (aaD D a) := by
  have hk : -((D.R.rS : ℤ) - ((a : ℕ) : ℤ)) = -(((D.R.rS - (a : ℕ) : ℕ)) : ℤ) := by
    rw [Nat.cast_sub a.2.le]
  unfold aaD
  rw [hk]
  exact corr_zpow_neg _ (dd_corr X) (ddE_ne X) (ddS_ne D) _
end Formalism.L2.SG.Pf.LocVolPrim
