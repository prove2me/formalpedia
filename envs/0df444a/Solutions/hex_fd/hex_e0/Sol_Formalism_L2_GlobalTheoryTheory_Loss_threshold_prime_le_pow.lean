-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.threshold_prime_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:04.894405+00:00
-- url     : https://prove2.me/submissions/5d414e9f-6e81-4171-bbcc-1fcc6b1f9db0

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_sq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_ec.hex_5e.Thm_Formalism_MainNotions_Lnk_winC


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
theorem _root_.solution (sK : SizeK L) : L.sc.p0 D.R.k ≤ L.sc.x ^ (36 : ℝ) := by
  have hx := scale_pos_alt L.sc
  unfold Scale.p0 Scale.A
  have h1 : (D.R.k : ℝ) ^ 2 ≤ L.sc.x ^ (10 : ℝ) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg D.R.k) (Lnk.winC sK) 2
    rw [pe_sq, show (2 : ℝ) * 5 = 10 by norm_num] at this
    exact this
  calc (D.R.k : ℝ) ^ 2 * L.sc.x ^ (26 : ℝ) ≤ L.sc.x ^ (10 : ℝ) * L.sc.x ^ (26 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le _)
    _ = L.sc.x ^ (36 : ℝ) := by
        rw [← Real.rpow_add hx]; norm_num
end Formalism.L2.GlobalTheoryTheory.Loss
