-- Prove2me | solution 2 for Formalism.MainNotions.DIV.Inh.integers_conjugation_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:15.07323+00:00
-- url     : https://prove2.me/submissions/0c5ce1a7-bf18-4a9c-a1ed-bdd20c3b0155

import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField Formalism.MainNotions
theorem solution (D : D7) (c : 𝓞 D.host.E) : ((integersConjugation D c : 𝓞 D.host.E) : D.host.E) = D.host.conj (c : D.host.E) := by 
  rfl
