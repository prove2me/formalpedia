-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cOne_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:50.866418+00:00
-- url     : https://prove2.me/submissions/288dab0d-6693-447b-9312-28c494c3f49e

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {c : Sz.Cfg} {bb : ℝ} (ok : c.Ok) (sm : c.Small bb) : 1 / 5 ≤ Sz.cOne c bb := by
  have hk : (4 : ℝ) ≤ c.k := by exact_mod_cast ok.hk
  have hm : (2 : ℝ) ≤ c.m := by exact_mod_cast ok.hm
  have hD := ok.hDel
  have hE : 9 / 10 ≤ Real.exp (-(2 * c.m * Real.log bb / c.k)) := by
    have h := Real.add_one_le_exp (-(2 * c.m * Real.log bb / c.k))
    linarith [sm.hmu]
  have hV : 0 ≤ c.vthp ∧ c.vthp ≤ 1 / 10 := by
    unfold Sz.Cfg.vthp
    split_ifs with ht
    · obtain ⟨hbp, -⟩ := ok.htop ht
      have hb1 := ok.hb1
      have hvth := sm.hvth
      unfold Sz.Cfg.vth at hvth
      have hbp0 : 0 < c.bp := by linarith
      rw [div_le_iff₀ (by linarith)] at hvth
      constructor
      · positivity
      · rw [div_le_iff₀ hbp0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg (by linarith : (0 : ℝ) ≤ c.k)
          (by linarith : (0 : ℝ) ≤ c.Del))]
    · norm_num
  unfold Sz.cOne
  rw [le_div_iff₀ (by linarith [hV.1])]
  norm_num
  linarith [hV.1, hV.2, hE]
end Formalism.MainNotions.BridgeLemma
