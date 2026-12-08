-- Prove2me | solution 3 for GlobalTheory.NegSpace.neg_sig
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:10.935092+00:00
-- url     : https://prove2.me/submissions/7897b63e-99b5-4384-a4f2-be318253d05b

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
theorem solution (W : HSpace E) (τ : E →+* ℂ) : (neg W).sig τ = ((W.sig τ).2, (W.sig τ).1) := by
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
  | (try unfold neg; try unfold sig; try unfold W.sig; first | rfl | ring | abel | norm_num | simp_all | grind)
