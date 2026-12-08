-- Prove2me | solution 3 for GlobalTheory.SgInf.SobTranslate.continuous_lmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:42.915582+00:00
-- url     : https://prove2.me/submissions/3d693583-4733-4c26-859a-7a4ea789d949

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.SobTranslate
variable {k r : ℕ}
theorem solution (a : Mat k r) : Continuous (lmulM a : Mt k r → Mt k r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
