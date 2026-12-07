-- Prove2me | solution 2 for Auto.aux_liftRaw_toLp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:47.446432+00:00
-- url     : https://prove2.me/submissions/b72354d8-05aa-4405-a0f3-97836a00077a

module
public import Mathlib
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
theorem solution {n : ℕ} (F : aux_RVector n → ℝ)
    (x : aux_RVector n) :
    aux_liftRaw F (WithLp.toLp 2 x) = F x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
