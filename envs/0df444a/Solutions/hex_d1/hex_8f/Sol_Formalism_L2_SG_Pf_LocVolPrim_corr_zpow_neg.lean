-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.corr_zpow_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:44:37.163714+00:00
-- url     : https://prove2.me/submissions/e385bf29-bfeb-47bf-bd33-068286a2af49

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_fb.hex_b5.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_pow
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_inv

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
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (ι : K ≃+* L)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution {A B} (h : CorrFI ι A B) (hA : A ≠ 0) (hB : B ≠ 0) (k : ℕ) :
    CorrFI ι (A ^ (-(k : ℤ))) (B ^ (-(k : ℤ))) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact corr_inv ι (corr_pow ι h k) (pow_ne_zero _ hA) (pow_ne_zero _ hB)
end Formalism.L2.SG.Pf.LocVolPrim
