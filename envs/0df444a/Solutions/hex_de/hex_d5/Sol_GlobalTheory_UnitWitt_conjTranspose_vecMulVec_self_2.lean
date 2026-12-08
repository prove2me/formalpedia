-- Prove2me | solution 2 for GlobalTheory.UnitWitt.conjTranspose_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:12.992861+00:00
-- url     : https://prove2.me/submissions/d62d1bff-19ea-410e-b2e8-2169e8bf709e

import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.UnitWitt
variable {E : Type} [Field E] [StarRing E] {r : ℕ}
theorem solution (w : Fin r → E) : (vecMulVec w (star w))ᴴ = vecMulVec w (star w) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold vecMulVec; try unfold star; first | rfl | simp_all | ring | omega | grind | aesop)
