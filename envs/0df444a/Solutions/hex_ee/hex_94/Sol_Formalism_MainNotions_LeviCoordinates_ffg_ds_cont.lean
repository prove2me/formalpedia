-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ffg_ds_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:42.549658+00:00
-- url     : https://prove2.me/submissions/b058c042-bcbf-42b7-bffd-e7205d7a37c5

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
import Theorems.hex_64.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_ffg_coef_cont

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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {φ : Formalism.REAL.UJ ε → ℂ} (hφ : IsDSCoef ε φ) : Continuous φ := by
  obtain ⟨H', i1, i2, i3, σ', v, w, hnt, hU, hI, hS, rfl⟩ := hφ
  exact ffg_coef_cont hU v w
end Formalism.MainNotions.LeviCoordinates
