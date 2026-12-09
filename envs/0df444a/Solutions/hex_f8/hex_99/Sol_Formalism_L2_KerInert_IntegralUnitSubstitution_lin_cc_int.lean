-- Prove2me | solution 1 for Formalism.L2.KerInert.IntegralUnitSubstitution.lin_cc_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:36.242529+00:00
-- url     : https://prove2.me/submissions/2a60afbd-7b8e-48c8-9f82-50588f1cd07a

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_a3.hex_c3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntUnit
import Theorems.hex_ea.hex_4e.Thm_Formalism_L2_KerInert_IntegralUnitSubstitution_lin_partial
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_7c.hex_a2.Thm_Formalism_FG_FormalGroupCoefficients_lin
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntegralUnitSubstitution
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
variable {p : ℕ} [Fact p.Prime]
variable (g : G1 p)
namespace Formalism.L2.KerInert.IntegralUnitSubstitution
theorem _root_.solution (hOk : g.Ok) {r : ℕ} (c : Fin r → ℂ_[p])
    (hc : ∀ j, IntegralMv (g.mulBy (c j) (Xv ()) : MvPowerSeries Unit ℂ_[p]))
    (ha : IntegralMv (g.add (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])) :
    MvPowerSeries.constantCoeff (g.lin c (fun j => Xv j) : MvPowerSeries (Fin r) ℂ_[p]) = 0 ∧
      IntegralMv (g.lin c (fun j => Xv j) : MvPowerSeries (Fin r) ℂ_[p]) :=
  lin_partial g hOk c hc ha Finset.univ
end Formalism.L2.KerInert.IntegralUnitSubstitution
