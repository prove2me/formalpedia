-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.tent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:24:26.126562+00:00
-- url     : https://prove2.me/submissions/54fecec2-6f30-4cb2-8ccf-333a6ff55a31

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution {x y : ℝ} (h : x ≠ y) (t : ℝ) : tent x (|x - y| / 2) t * tent y (|x - y| / 2) t = 0 := by
  have hd : 0 < |x - y| / 2 := by have := abs_pos.2 (sub_ne_zero.2 h); linarith
  by_cases h1 : |x - y| / 2 ≤ |t - x|
  · have : tent x (|x - y| / 2) t = 0 := by
      unfold tent
      apply max_eq_left
      have := (one_le_div hd).2 h1
      linarith
    rw [this, zero_mul]
  · have h2 : |x - y| / 2 ≤ |t - y| := by
      by_contra h2
      have h1 := not_le.1 h1
      have h2 := not_le.1 h2
      have : |x - y| ≤ |t - x| + |t - y| := by
        have e : x - y = (t - y) - (t - x) := by ring
        rw [e]
        have := abs_sub (t - y) (t - x)
        linarith
      linarith
    have : tent y (|x - y| / 2) t = 0 := by
      unfold tent
      apply max_eq_left
      have := (one_le_div hd).2 h2
      linarith
    rw [this, mul_zero]
end Formalism.MainNotions.SchurRelationsDiscreteSeries
