-- Prove2me | solution 3 for GlobalTheory.PolarU.continuous_pY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:57.953383+00:00
-- url     : https://prove2.me/submissions/fe4b2d69-8058-499c-b3cd-92e0944a1251

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
variable {p q : ℕ}
theorem solution : Continuous (pY : (Fin p → Fin q → ℂ) → Mat p q) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Mat; first | fun_prop | continuity | measurability | simp_all | aesop)
