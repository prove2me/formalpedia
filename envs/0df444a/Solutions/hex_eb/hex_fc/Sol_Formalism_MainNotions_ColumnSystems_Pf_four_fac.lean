-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.four_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:06:34.813045+00:00
-- url     : https://prove2.me/submissions/e6466786-b882-4be4-bd53-4279fb04e6d0

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {e1 e2 x z w : ℝ} (h1 : 0 ≤ e1) (h1' : e1 ≤ 1) (h2 : 0 ≤ e2) (h2' : e2 ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hz : 0 ≤ z) (hw : 1 - z ≤ w) : 1 - e1 - e2 - x - z ≤ (1 - e1) * (1 - e2) * (1 - x) * w := by
  have hP0 : 0 ≤ (1 - e1) * (1 - e2) * (1 - x) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hP1 : (1 - e1) * (1 - e2) * (1 - x) ≤ 1 := by
    have a : (1 - e1) * (1 - e2) ≤ 1 := by nlinarith
    have b : 0 ≤ (1 - e1) * (1 - e2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hPlow : 1 - e1 - e2 - x ≤ (1 - e1) * (1 - e2) * (1 - x) := by
    nlinarith [mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.2 hx'), mul_nonneg h1 hx, mul_nonneg h2 hx]
  have hw' : (1 - e1) * (1 - e2) * (1 - x) * (1 - z) ≤ (1 - e1) * (1 - e2) * (1 - x) * w :=
    mul_le_mul_of_nonneg_left hw hP0
  nlinarith [mul_nonneg (sub_nonneg.2 hP1) hz]
end Formalism.MainNotions.ColumnSystems.Pf
