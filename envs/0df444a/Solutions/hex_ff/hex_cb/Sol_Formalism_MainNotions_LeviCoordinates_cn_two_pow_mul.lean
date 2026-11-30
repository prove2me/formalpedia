-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_two_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:42.255319+00:00
-- url     : https://prove2.me/submissions/8635dd4f-a078-40f9-bd30-685bd81280dc

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Theorems.hex_b4.hex_2e.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_pow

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
theorem _root_.solution (q : ℕ) {B : ℝ} : (2 : ℝ≥0∞) ^ q * ENNReal.ofReal (B / 2 ^ q) = ENNReal.ofReal B := by
  rw [cn_two_pow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
end Formalism.MainNotions.LeviCoordinates
