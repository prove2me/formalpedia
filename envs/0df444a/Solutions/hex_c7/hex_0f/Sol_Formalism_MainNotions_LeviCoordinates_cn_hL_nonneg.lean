-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_hL_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:42.315487+00:00
-- url     : https://prove2.me/submissions/ec3c7a2e-e830-4284-8f9e-a227b9f08d64

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi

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
theorem _root_.solution (f j : ℕ) {ts : ℝ} (h0 : 0 < ts) (s : ℝ) : 0 ≤ cn_hL f j ts s :=
  Set.indicator_nonneg (fun s hs => by have := lt_of_lt_of_le h0 hs.1; positivity) s
end Formalism.MainNotions.LeviCoordinates
