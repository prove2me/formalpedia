-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Flat.subframe_continuous_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:28:17.489128+00:00
-- url     : https://prove2.me/submissions/59fa8649-508e-4be6-9b5d-45d6934704e1

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open scoped ComplexOrder MatrixOrder
variable {g k : ℕ}
theorem solution :
    Continuous fun M : Matrix (Fin g) (Fin k) ℂ => ((Mᵀ * M.map star).det).re := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold M.map; try unfold star; try unfold det; first | fun_prop | continuity | measurability | simp_all | aesop)
