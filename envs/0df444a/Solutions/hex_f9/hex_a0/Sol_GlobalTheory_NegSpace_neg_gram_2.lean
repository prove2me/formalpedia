-- Prove2me | solution 2 for GlobalTheory.NegSpace.neg_gram
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:49.291357+00:00
-- url     : https://prove2.me/submissions/68bfaa3a-fd22-45ff-8e00-3bb24bba9356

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
