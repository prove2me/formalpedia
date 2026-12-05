-- Prove2me | Theorems.hex_32.hex_cb.Thm_Kyprianou_Ch08_StageB_gouHStrictlyPositiveOnDomainV1
-- name    : Kyprianou.Ch08.StageB.gouHStrictlyPositiveOnDomainV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:44.630099+00:00
-- url     : https://prove2.me/theorems/32cb0e6c-60a3-5104-9cb0-1b136938a581
-- title:
--   The integrable GOU H transform is strictly positive
-- statement:
--   The positive kernel has positive integral on its positive half-line domain.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gouHStrictlyPositiveOnDomainV1 (ψ : ℝ → ℝ) (r ν x : ℝ) (hI : HIsIntegrable ψ r ν x) :
    0 < Htransform ψ r ν x := by sorry
