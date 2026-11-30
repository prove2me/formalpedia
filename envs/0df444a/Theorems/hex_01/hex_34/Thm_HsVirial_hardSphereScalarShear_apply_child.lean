-- Prove2me | Theorems.hex_01.hex_34.Thm_HsVirial_hardSphereScalarShear_apply_child
-- name    : HsVirial.hardSphereScalarShear_apply_child
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:10.435224+00:00
-- url     : https://prove2.me/theorems/0134c4fa-5777-5ed0-8144-5aafac460a52
-- title:
--   Hs Virial: hard Sphere Scalar Shear apply child
-- statement:
--   The Hs Virial construction uses the hard Sphere Scalar Shear apply child property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L232-L239
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTree.lean#L232-L239

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereScalarShear_apply_child
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent child : ι) (hpc : parent ≠ child) (x : ι → ℝ) :
    hardSphereScalarShear parent child hpc x child = x child - x parent := by sorry
