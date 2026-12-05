-- Prove2me | solution 1 for GlobalTheory.UnitaryCharRot.boostInv_boost
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:48:22.667281+00:00
-- url     : https://prove2.me/submissions/fbedd528-d496-4985-9025-ecc59013d3d8

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCharRot
open Complex
theorem solution : boostInv * boost = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost, boostInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff, map_div₀, map_ofNat] <;>
    (try constructor) <;> (first | trivial | (ring_nf; done) | (norm_num; done))
