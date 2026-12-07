-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.fhTau_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:32.814697+00:00
-- url     : https://prove2.me/submissions/613f8a9f-c882-47eb-a991-cfb28ce5cffb

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem solution (π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
    (hU : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) π) (g : KG (fun _ : Fin k => true)) :
    ((fhTau π hU g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = π (toMK g) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
