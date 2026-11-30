-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_wt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:57:39.767085+00:00
-- url     : https://prove2.me/submissions/b263f3ac-f712-4993-b81b-9fd43eccc7f7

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
theorem _root_.solution {a : ℕ} (j : Fin a → ℕ) (f : ℕ) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) : 0 ≤ cn_wt j f t :=
  Finset.prod_nonneg fun x _ => by have := (ht.2 x).1; positivity
end Formalism.MainNotions.LeviCoordinates
