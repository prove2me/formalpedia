-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.winJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:38.486141+00:00
-- url     : https://prove2.me/submissions/911a8ac2-64ec-4de9-b059-80e7e3980167

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_78.hex_ac.Thm_Formalism_MainNotions_Lnk_rpow_nat
import Theorems.hex_d1.hex_e1.Thm_Formalism_MainNotions_Lnk_four_le
import Theorems.hex_f6.hex_9f.Thm_Formalism_MainNotions_Lnk_f_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (sN : SizeN L) (c6 : ℝ) (h3 : 3 ≤ L.sc.x)
    (hE3 : L.sc.x ^ (7 : ℝ) ≤ Real.exp (c6 * L.sc.x ^ (L.sc.eps / 8))) :
    2 * (D.R.f : ℝ) * (L.sc.x + 1) * Real.exp (-(c6 * L.sc.x ^ (L.sc.eps / 8))) ≤ 1 / L.sc.x := by
  have hx : 0 < L.sc.x := by linarith
  have hf := f_le sN
  have h4 := four_le _ h3
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, rpow_nat] at hE3
  have h1 : 2 * (D.R.f : ℝ) * (L.sc.x + 1) * L.sc.x ≤ L.sc.x ^ 7 := by
    calc 2 * (D.R.f : ℝ) * (L.sc.x + 1) * L.sc.x ≤ 2 * (2 * L.sc.x ^ 3) * (L.sc.x + 1) * L.sc.x := by gcongr
      _ = L.sc.x ^ 4 * (4 * (L.sc.x + 1)) := by ring
      _ ≤ L.sc.x ^ 4 * L.sc.x ^ 3 := by gcongr
      _ = L.sc.x ^ 7 := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hx, one_mul]
  exact h1.trans hE3
end Formalism.MainNotions.Lnk
