-- Prove2me | Theorems.hex_0e.hex_c7.Thm_HsVirial_testToLp_apply
-- name    : HsVirial.testToLp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:20.088924+00:00
-- url     : https://prove2.me/theorems/0ec7a8db-d321-5f49-9399-fc793a29dac0
-- title:
--   Hs Virial: test To Lp apply
-- statement:
--   The Hs Virial construction uses the test To Lp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L55-L57
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereClosePair.lean#L55-L57

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.testToLp_apply (z : Fin 3 → ℝ) (i : Fin 3) :
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) z).ofLp i = z i := by sorry
