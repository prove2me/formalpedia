-- Prove2me | solution 1 for HsVirial.hardSphereActiveExact_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:23:46.844709+00:00
-- url     : https://prove2.me/submissions/47f35e2f-390a-4b75-b40b-b37f6b99f5d1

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
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) (i j : Fin k) :
    hardSphereActiveExact r s(i, j) =
      decide (‖hardSpherePosition r i - hardSpherePosition r j‖ < (1 : ℝ)) := by
  rfl
end HsVirial
