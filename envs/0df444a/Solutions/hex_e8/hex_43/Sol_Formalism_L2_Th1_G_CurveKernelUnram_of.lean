-- Prove2me | solution 1 for Formalism.L2.Th1.G.CurveKernelUnram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:15:44.006468+00:00
-- url     : https://prove2.me/submissions/ff6b100e-bc17-4653-a389-7749dc0a50b4

import Definitions.hex_b4.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementU
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_3d.hex_fe.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveKernelUnramOf
import Theorems.hex_69.hex_b1.Thm_Formalism_L2_Th1_G_curveJetsUnram
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_f8.hex_71.Thm_Formalism_L2_Th1_C_phOIsPh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (jetPair)
open WeierstrassCurveSeries
namespace Formalism.L2.Th1.G
theorem _root_.solution (hK : KernelTwo) : CurveKernelUnram := by
  intro K _ _ _ W hc h2 s2 al albar t ι _ neg xP yP hE hx hy hNal hal ht hd hb hs n _ c hcn G hG P hP
  obtain ⟨hlp, -, -, -, hU⟩ := curveFrame K (unitBall K) W hc
  have hph0 : PowerSeries.constantCoeff (Formalism.L2.Th1.B.phO s2 (wpReg W) (logSer W)) = 0 :=
    (phOIsPh K (wpReg W) (logSer W) s2 hlp.1 hlp.2.1).2.1
  exact (hK K (logSer W) (expSer W) _ hlp hU hph0
    (curveJetsUnram K W hc h2 s2 al albar t ι neg xP yP hE hx hy hNal hal ht hd hb hs)
    n c hcn G hG).2 P hP
end Formalism.L2.Th1.G
