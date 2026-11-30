-- Prove2me | solution 1 for HsVirial.hardSphereLens_eq_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:31:22.574152+00:00
-- url     : https://prove2.me/submissions/55d43aa9-0580-4c1c-8a60-9ae2b4317cf5

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry

set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section
namespace HsVirial
theorem _root_.solution (s : ℝ) :
    hardSphereLens s = Real.pi / 12 * (16 - 12 * s + s ^ 3) := by
  unfold hardSphereLens
  ring
end HsVirial
