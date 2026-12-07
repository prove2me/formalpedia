-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.TmR_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:37.271906+00:00
-- url     : https://prove2.me/submissions/4eb12475-9b85-4257-95df-d32756ce4b22

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
theorem solution (hT : RestTmFQ X) (v : X.Pl) (j i : ℕ) (F : X.FQ j) :
    ((TmR X hT v j i F : X.FQ j) : X.Fm j) = X.Tm v i j F := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
