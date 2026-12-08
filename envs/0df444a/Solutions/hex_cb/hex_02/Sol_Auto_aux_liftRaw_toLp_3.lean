-- Prove2me | solution 3 for Auto.aux_liftRaw_toLp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:09.55543+00:00
-- url     : https://prove2.me/submissions/680214e4-0c56-4460-856b-942053c35969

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold aux_liftRaw; try unfold WithLp.toLp; first | rfl | omega | ring | norm_num | simp_all | grind)
