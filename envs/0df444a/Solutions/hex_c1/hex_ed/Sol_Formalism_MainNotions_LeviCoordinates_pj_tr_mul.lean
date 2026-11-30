-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:18:22.465079+00:00
-- url     : https://prove2.me/submissions/88ff1c0f-f48b-4814-b3fb-069d6c621aad

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Theorems.hex_c6.hex_7b.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_U
import Theorems.hex_6c.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_ext
import Theorems.hex_62.hex_8c.Thm_P2M_Formalism_MainNotions_BridgeLemma_rep_mul_apply__f44375b57e6b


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
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (g h : X.I.Ginf) : X.σs (g * h) = X.σs g ∘L X.σs h := by
  refine pj_tr_ext X hX _ _ fun x => ?_
  have hT := hX.2.1.2.2.1.2.1
  rw [ContinuousLinearMap.comp_apply, hT, hT, hT]
  congr 1
  funext v
  exact rep_mul_apply' (homOf (X.σ v) (pj_tr_U X hX v)) (g v) (h v) (x v)
end Formalism.MainNotions.LeviCoordinates
