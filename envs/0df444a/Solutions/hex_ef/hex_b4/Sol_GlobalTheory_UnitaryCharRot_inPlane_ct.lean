-- Prove2me | solution 1 for GlobalTheory.UnitaryCharRot.inPlane_ct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:34:18.894129+00:00
-- url     : https://prove2.me/submissions/0f122682-bd67-4b60-a7d4-56aec7d8efdb

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_UnitaryCharRot_embT_ct
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_UnitaryCharRot_emb_ct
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
variable {R S : ℕ}
variable (i0 : Fin R) (j0 : Fin S)
theorem solution (M : Matrix (Fin 2) (Fin 2) ℂ) : (inPlane i0 j0 M)ᴴ = inPlane i0 j0 Mᴴ := by
  simp [inPlane, Matrix.conjTranspose_mul, emb_ct, embT_ct, Matrix.mul_assoc]
