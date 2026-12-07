-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.bwp_continuous_of_matrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:59.026816+00:00
-- url     : https://prove2.me/submissions/aca4b023-1896-45a5-aaa6-255d05bdfb5c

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
