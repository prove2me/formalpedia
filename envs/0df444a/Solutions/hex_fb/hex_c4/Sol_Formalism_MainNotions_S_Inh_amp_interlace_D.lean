-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_interlace_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:26.183307+00:00
-- url     : https://prove2.me/submissions/016c5b2e-2e2d-4260-922f-a65ea9a6862e

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_98.hex_42.Thm_Formalism_MainNotions_S_Inh_amp_lamSH_congr
import Theorems.hex_5a.hex_9d.Thm_Formalism_MainNotions_S_Inh_amp_interlace_P

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (w : D.what₂.Word) (τ : D.what₂.Tau) :
    InterlaceS (by omega) (uS D w τ) (lamD D τ) := by
  have e : lamD D τ = lamSH D.R (D.hcW w τ) :=
    amp_lamSH_congr D.R (D.hc τ) (D.hcW w τ) (D.hcW_v w τ).symm (D.hcW_b w τ).symm
  rw [e]
  exact amp_interlace_P D.R (D.hcW w τ)
end Formalism.MainNotions.S.Inh
