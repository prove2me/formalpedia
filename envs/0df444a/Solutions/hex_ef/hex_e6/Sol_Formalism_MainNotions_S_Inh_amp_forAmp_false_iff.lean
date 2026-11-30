-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_forAmp_false_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:33.45468+00:00
-- url     : https://prove2.me/submissions/47b65dc4-cce7-44c4-b37d-461fa459b632

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton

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
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C1 : ℝ) :
    ForAmp D large₂ C1 (fun _ _ _ _ _ _ _ _ => False) ↔ ¬ amp_HAmp D large₂ C1 := by
  constructor
  · rintro h ⟨τ, w, w', θ, W, A, γ, p, θ', νR, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact h τ w w' h1 θ h2 W h3 A h4 h5 γ p h6 θ' h7 νR h8
  · intro h τ w w' h1 θ h2 W h3 A h4 h5 γ p h6 θ' h7 νR h8
    exact h ⟨τ, w, w', θ, W, A, γ, p, θ', νR, h1, h2, h3, h4, h5, h6, h7, h8⟩
end Formalism.MainNotions.S.Inh
