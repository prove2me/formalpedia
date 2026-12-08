-- Prove2me | solution 3 for QEC.Locality.restrictBinaryTo_eq_embeddedLocalPauli
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:57.443557+00:00
-- url     : https://prove2.me/submissions/09a65c04-ad9f-4abb-b3c8-a87db3203a42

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold restrictBinaryTo; try unfold S.selected; try unfold embeddedLocalPauli; first | rfl | ring | abel | norm_num | simp_all | grind)
