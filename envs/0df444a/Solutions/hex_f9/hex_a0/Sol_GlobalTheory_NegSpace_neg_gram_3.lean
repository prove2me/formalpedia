-- Prove2me | solution 3 for GlobalTheory.NegSpace.neg_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:37.663773+00:00
-- url     : https://prove2.me/submissions/e02cce5f-1e17-4f3c-b945-a47c4fb28f94

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
open GlobalTheory GlobalTheory.NegSpace
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution (W : HSpace E) : (neg W).gram = -W.gram := by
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
  | (try unfold neg; try unfold gram; try unfold W.gram; first | rfl | ring | abel | norm_num | simp_all | grind)
