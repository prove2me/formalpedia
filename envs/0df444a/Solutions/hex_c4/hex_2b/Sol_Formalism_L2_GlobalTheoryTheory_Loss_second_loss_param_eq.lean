-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.second_loss_param_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:53:15.657143+00:00
-- url     : https://prove2.me/submissions/d2d912d8-0368-4e24-8be0-ad6eea227151

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_83.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_bp
import Theorems.hex_fd.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_wpp
import Theorems.hex_c0.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_lx
import Theorems.hex_a9.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_Loss_loss_delta_param_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (tie : ParTie P L K C bo Cr) :
    P.Q₂ = max C 0 * (L.sc.b' / L.sc.x + L.etaSz + L.Sc +
      (L.sc.w'' D.R.n + D.R.t) * Real.log L.sc.x / L.sc.delta1) + bo := by
  unfold Par.Q₂; rw [tie.C, pd_bp tie, tie.x, tie.η, tie.Sc, pd_wpp tie, tie.t, pd_lx tie, loss_delta_param_eq tie, tie.bo]
end Formalism.L2.GlobalTheoryTheory.Loss
