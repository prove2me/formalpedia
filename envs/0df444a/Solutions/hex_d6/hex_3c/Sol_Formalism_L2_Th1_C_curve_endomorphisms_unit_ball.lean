-- Prove2me | solution 1 for Formalism.L2.Th1.C.curve_endomorphisms_unit_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:10.367255+00:00
-- url     : https://prove2.me/submissions/0a9ce279-9f83-4ec9-bd49-f734115e6b92

import Definitions.hex_92.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoUnitBall
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_aa.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_UnitBall
import Theorems.hex_a1.hex_e6.Thm_Formalism_L2_Th1_C_inv_mem_unitBall
import Theorems.hex_5a.hex_3d.Thm_Formalism_L2_Th1_C_curve_frame_unit_ball
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_C_curveEndoAll
import Theorems.hex_78.hex_4b.Thm_Formalism_L2_Th1_C_jetsShape
import Theorems.hex_bd.hex_42.Thm_Formalism_L2_Th1_C_jetsUnramified
import Theorems.hex_8a.hex_20.Thm_Formalism_L2_Th1_C_unitBallClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg xS xPlus)
namespace Formalism.L2.Th1.C
theorem _root_.solution : CurveEndoUnitBall := by
  intro K _ _ _ h2 W hW s2 O _ _ _ τ hτ hstar hsa h2O hsum Dn hDn hdata
  obtain ⟨hc, hfr, hF1⟩ := curve_frame_unit_ball K h2 W hW s2
  have h2R : (2 : K)⁻¹ ∈ Formalism.G.unitBall K := inv_mem_unitBall h2
  have hall := (curveEndoAll K (Formalism.G.unitBall K) (unitBallClosed K) h2R W hc s2 hF1 O τ hτ hstar
    hsa h2O hsum Dn hDn (by
      intro α hα
      obtain ⟨ι, iF, neg, xP, yP, h1, hx, hy, hN, hn, hb, hs⟩ := hdata α hα
      exact ⟨ι, iF, neg, xP, yP, h1, hx, hy, hN, hn.le, inv_mem_unitBall hn, hb, hs⟩)).1
  have hm1 : PhNormAt (Formalism.G.unitBall K) (logSer W) (expSer W)
      (Formalism.L2.Th1.B.phO s2 (wpReg W) (logSer W)) (-1) (-1) := by
    have h := (hall (-1)).2.1
    simpa only [star_neg, star_one, map_neg, map_one] using h
  refine ⟨hall, (jetsShape K (Formalism.G.unitBall K) _ _ _ hfr hF1 hm1 h2R).1, ?_⟩
  intro α hα
  have hne : τ α ≠ τ (star α) := by
    intro h
    rw [h, sub_self, norm_zero] at hα
    exact zero_ne_one hα
  exact (jetsUnramified K (Formalism.G.unitBall K) _ _ _ (τ α) (τ (star α)) hfr hF1 hm1 h2R
    (hall α).2.2.1 (inv_mem_unitBall hα) hne).2
end Formalism.L2.Th1.C
