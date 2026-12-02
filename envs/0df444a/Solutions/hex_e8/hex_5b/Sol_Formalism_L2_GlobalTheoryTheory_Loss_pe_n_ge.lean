-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pe_n_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:42.475367+00:00
-- url     : https://prove2.me/submissions/fcda116a-b1df-4ac1-8871-d004503ce045

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_71.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_np
import Theorems.hex_44.hex_1d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_n
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (sN : SizeN L) : L.sc.x ^ 2 ≤ (2 : ℝ) ^ D.R.e := by
  have hx := scale_pos_alt L.sc
  have hp : 0 < L.sc.x ^ (L.sc.eps / 100) := Real.rpow_pos_of_pos hx _
  have h1 : L.sc.x ^ (L.sc.eps / 100) * L.sc.x ^ 2 ≤ (D.R.n : ℝ) := by
    rw [pe_np, ← Real.rpow_add hx]
    refine le_trans (Lnk.rpow_mono' _ ?_) sN.1
    unfold szTh
    push_cast
    linarith [L.sc.eps_pos]
  have h2 : (D.R.o : ℝ) * (2 : ℝ) ^ D.R.e ≤ L.sc.x ^ (L.sc.eps / 100) * (2 : ℝ) ^ D.R.e :=
    mul_le_mul_of_nonneg_right L.o_tie (by positivity)
  exact le_of_mul_le_mul_left (h1.trans ((pe_n D.R).2.trans h2)) hp
end Formalism.L2.GlobalTheoryTheory.Loss
