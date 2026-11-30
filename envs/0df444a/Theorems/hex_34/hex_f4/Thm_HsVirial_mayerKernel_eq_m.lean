-- Prove2me | Theorems.hex_34.hex_f4.Thm_HsVirial_mayerKernel_eq_m
-- name    : HsVirial.mayerKernel_eq_m
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:27.050466+00:00
-- url     : https://prove2.me/theorems/34f4a11a-0b0d-58a1-8499-8e5b17584ffc
-- title:
--   Hs Virial: mayer Kernel eq m
-- statement:
--   The Hs Virial construction uses the mayer Kernel eq m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L140-L170
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L140-L170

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
omit [LinearOrder (Sym2 V)]

theorem HsVirial.mayerKernel_eq_m (x : Sym2 V → Bool) :
    mayerKernel x = m (overlapGraph x) := by sorry
