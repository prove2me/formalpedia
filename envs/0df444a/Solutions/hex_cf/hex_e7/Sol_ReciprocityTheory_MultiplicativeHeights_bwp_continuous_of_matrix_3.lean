-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.bwp_continuous_of_matrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:28:09.886102+00:00
-- url     : https://prove2.me/submissions/0e1a8f5a-c20c-4070-8074-2043db3ab4ac

import Mathlib
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_f4.hex_85.Def_ReciprocityTheory_SemistableReduction_BWPolyA
import Definitions.hex_88.hex_b2.Def_ReciprocityTheory_SemistableReduction_BWPolyC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Polynomial
theorem solution {p : ℕ} :
    Continuous (fun y : Fin p → Fin p → ℂ => Matrix.of y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Matrix.of; first | fun_prop | continuity | measurability | simp_all | aesop)
