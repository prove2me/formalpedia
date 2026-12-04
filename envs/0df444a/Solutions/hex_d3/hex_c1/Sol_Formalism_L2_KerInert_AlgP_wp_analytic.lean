-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.wp_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:59:35.904553+00:00
-- url     : https://prove2.me/submissions/8a0e62e2-b6ea-4983-960c-83db003fee4e

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_42.hex_46.Thm_Formalism_L2_KerInert_AlgP_ev_add_notMem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_42.hex_23.Thm_Formalism_L2_KerInert_AlgP_analyticAt_of_eventually
import Theorems.hex_42.hex_00.Thm_Formalism_L2_Th1_E_AddThm_hasDerivAt_P
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) {P : ℂ} (hP : P ∉ L.lattice) :
    AnalyticAt ℂ (fun z => L.weierstrassP (z + P)) 0 :=
  analyticAt_of_eventually ((ev_add_notMem L hP).mono fun z hz =>
    ((PDeriv.hasDerivAt_P L hz).comp_add_const z P).differentiableAt)
end Formalism.L2.KerInert.AlgP
