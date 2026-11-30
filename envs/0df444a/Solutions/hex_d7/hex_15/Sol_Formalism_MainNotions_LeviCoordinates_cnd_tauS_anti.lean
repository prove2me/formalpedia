-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_tauS_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:29:34.451821+00:00
-- url     : https://prove2.me/submissions/9df41d46-edce-409b-bac0-ddb5a234e499

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {C₁ C₁' : ℝ} (h : C₁ ≤ C₁') (hY : 2 ≤ cn_Y X) :
    cn_tauS X C₁' ≤ cn_tauS X C₁ := by
  have hq : (0 : ℝ) ≤ (X.qq : ℝ) := Nat.cast_nonneg _
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
end Formalism.MainNotions.LeviCoordinates
