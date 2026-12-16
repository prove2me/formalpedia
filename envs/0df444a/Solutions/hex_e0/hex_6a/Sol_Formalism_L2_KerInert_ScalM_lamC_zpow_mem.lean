-- Prove2me | solution 1 for Formalism.L2.KerInert.ScalM.lamC_zpow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:35.685602+00:00
-- url     : https://prove2.me/submissions/bf34e273-aef6-4985-acfa-1b72e0c44cdc

import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_fc.hex_09.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_SameChart
import Definitions.hex_dd.hex_c2.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MInvFdOfCharts
import Theorems.hex_e2.hex_25.Thm_Formalism_L2_KerInert_ScalM_qbar_zpow_mem
import Theorems.hex_ff.hex_df.Thm_Formalism_L2_KerInert_ScalM_lamC_of_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ScalM
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ScalM
theorem _root_.solution {s : ℂ} (hs : s ∈ TaylorLogMetric.Qbar) (n : ℤ) : TaylorLogMetric.lamC lam (s ^ n) = (TaylorLogMetric.lamC lam s) ^ n := by
  rw [lamC_of_mem lam (qbar_zpow_mem hs n), lamC_of_mem lam hs, ← map_zpow₀]
  rfl
end Formalism.L2.KerInert.ScalM
