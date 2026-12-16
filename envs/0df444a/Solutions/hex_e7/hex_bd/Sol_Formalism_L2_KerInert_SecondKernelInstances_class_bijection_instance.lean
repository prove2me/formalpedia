-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelInstances.class_bijection_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:11:58.588105+00:00
-- url     : https://prove2.me/submissions/e43f7256-df2c-4d74-be36-4ab8e689260c

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Definitions.hex_ea.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelInstances
import Theorems.hex_19.hex_fe.Thm_Formalism_L2_KerInert_SecondKernelInstances_clsBij_of
import Theorems.hex_80.hex_f2.Thm_Formalism_L2_Th1_C_Calc_cls_surj
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelInstances
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2
namespace Formalism.L2.KerInert.SecondKernelInstances
theorem _root_.solution : ClsBijInst := by
  intro D L hT Gi Gl Kc0 Dx cX ex u μ w h _ Fl Lv Ch KA std vp unif eO eO_spec dG dG_spec om Y j hj
  exact clsBij_of (X := sysAt Ch std vp unif eO eO_spec dG dG_spec om) KA.cls j (hj.trans_eq KA.fl_m.symm)
    (fun a a' L0 L1 h0 h1 => KA.cls_iff j hj a a' L0 L1 h0 h1) (KA.cls_surj j hj)
end Formalism.L2.KerInert.SecondKernelInstances
