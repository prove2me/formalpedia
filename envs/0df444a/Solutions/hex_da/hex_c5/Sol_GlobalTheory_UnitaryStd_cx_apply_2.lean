-- Prove2me | solution 2 for GlobalTheory.UnitaryStd.cx_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:35.698484+00:00
-- url     : https://prove2.me/submissions/5705728e-1a0e-4eb2-81dc-f3bce5f75c32

import Mathlib
import Definitions.hex_75.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryStd
variable {r g : ℕ}
variable {E : Type} [Field E] [NumberField E] (ρ : 𝓞 E →+* Matrix (Fin r) (Fin r) ℤ) (g : ℕ)
variable {ρ g}
variable (ρ g)
theorem solution (x : Lat ρ g) (i : Fin r) : cx ρ g x i = ((x i).2, -(x i).1) := by 
  rfl
