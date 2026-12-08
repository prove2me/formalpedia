-- Prove2me | solution 3 for BKAR.Forest.ActiveExtension.consGrowth_firstStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:38:35.306482+00:00
-- url     : https://prove2.me/submissions/e699b401-13fc-46d9-ab4d-629148e4fcab

import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : ActiveExtension F e)
    (tail : OrderedGrowth h.forest order G) :
    (h.consGrowth tail).firstStep = h.extension := by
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
  | (try unfold h.consGrowth; try unfold tail; try unfold firstStep; first | rfl | ring | abel | norm_num | simp_all | grind)
