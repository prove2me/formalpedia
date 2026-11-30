-- Prove2me | Theorems.hex_18.hex_d6.Thm_HsVirial_abs_mayerKernel_eq_nbc
-- name    : HsVirial.abs_mayerKernel_eq_nbc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:24.238307+00:00
-- url     : https://prove2.me/theorems/18d6281e-ec09-5e81-b2ac-72d2bbd8d05c
-- title:
--   Hs Virial: abs mayer Kernel eq nbc
-- statement:
--   The Hs Virial construction uses the abs mayer Kernel eq nbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L579-L598
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L579-L598

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
open Classical

theorem HsVirial.abs_mayerKernel_eq_nbc (x : Sym2 V → Bool) :
    intMagnitude (mayerKernel x) =
      if (overlapGraph x).Connected then (NBC (overlapGraph x) : ℝ≥0∞) else 0 := by sorry
