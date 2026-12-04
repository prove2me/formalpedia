-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.integral_psubstX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:55:02.83048+00:00
-- url     : https://prove2.me/submissions/792eed8d-538f-4baa-93ab-6dfdfc1f9150

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_12.hex_05.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_one
import Theorems.hex_bb.hex_87.Thm_Formalism_L2_KerInert_JetIntegrality_integral_subst
import Theorems.hex_3b.hex_91.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_integral_subst
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution {r : ℕ} (i : Fin r) {w : PowerSeries ℂ_[p]} (hw : ∀ n, IsIntP (PowerSeries.coeff n w)) :
    IntegralMv (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) w) := by
  rw [PowerSeries.subst_def]
  refine integral_subst _ (fun _ => MvPowerSeries.constantCoeff_X i) (fun _ n => ?_) (fun n => ?_)
  · classical
    rw [MvPowerSeries.coeff_X]
    split_ifs
    · exact isPadicIntegral_one
    · exact isPadicIntegral_zero
  · have := hw (n ())
    have e : MvPowerSeries.coeff n (w : MvPowerSeries Unit ℂ_[p]) = PowerSeries.coeff (n ()) w := by
      rw [PowerSeries.coeff_def rfl]
    rw [e]; exact this
end Formalism.L2.KerInert.JetIntegrality
