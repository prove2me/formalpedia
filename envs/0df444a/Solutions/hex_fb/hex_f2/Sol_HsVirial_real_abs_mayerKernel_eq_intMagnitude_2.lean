-- Prove2me | solution 2 for HsVirial.real_abs_mayerKernel_eq_intMagnitude
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:26.196372+00:00
-- url     : https://prove2.me/submissions/cfec3657-89bb-47a0-9b63-cf408cd3e045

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
