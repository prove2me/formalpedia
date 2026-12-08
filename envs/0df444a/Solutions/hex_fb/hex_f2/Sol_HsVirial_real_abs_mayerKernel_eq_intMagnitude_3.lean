-- Prove2me | solution 3 for HsVirial.real_abs_mayerKernel_eq_intMagnitude
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:44.878604+00:00
-- url     : https://prove2.me/submissions/7779460f-30eb-4584-bf55-0e3ae82dc46e

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution
    {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
    (x : Sym2 V → Bool) :
    |(mayerKernel x : ℝ)| = (mayerKernel x).natAbs := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mayerKernel; try unfold natAbs; first | rfl | ring | abel | norm_num | simp_all | grind)
