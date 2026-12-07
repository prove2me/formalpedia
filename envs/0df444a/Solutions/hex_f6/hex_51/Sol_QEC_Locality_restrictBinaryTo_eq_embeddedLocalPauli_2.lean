-- Prove2me | solution 2 for QEC.Locality.restrictBinaryTo_eq_embeddedLocalPauli
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:30.94797+00:00
-- url     : https://prove2.me/submissions/15a95b3c-7389-4258-b0d7-d91c1aa9f8be

import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_77.hex_bf.Def_QEC_Coding_Stabilizer_FixedGeneratorInteraction
import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding
open PauliSymplectic
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution (S : FiniteSubsystem ι) (E : Binary ι) :
    restrictBinaryTo S.selected E = embeddedLocalPauli S (localIndexOfBinary S E) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
