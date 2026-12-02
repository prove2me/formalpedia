-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pd_wz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:18:26.865508+00:00
-- url     : https://prove2.me/submissions/ba1a73ad-61e4-4479-8f38-1677a9d73648

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_fd.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_wpp
import Theorems.hex_e3.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_fill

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
    ∀ j ∈ SizeData₂.lifts D, ∀ t ∈ TTv D, ∀ p ∈ PsAt L, ∀ i ∈ (ldAt X K C bo).Iex j t p,
      Odd i ∧ P.wpp ≤ (ldAt X K C bo).wz j t p i := by
  intro j _ t _ p _ i hi
  refine ⟨(Finset.mem_filter.mp hi).2, ?_⟩
  rw [pd_wpp tie]
  exact pd_fill X j _
end Formalism.L2.GlobalTheoryTheory.Loss
