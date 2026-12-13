-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_reference_bounds_empty
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:04:07.497665+00:00
-- url     : https://prove2.me/submissions/bcbfb827-ed2e-4bae-a3f4-afcf096c2001

import Definitions.hex_23.hex_13.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBoundsSeed
open DynApproxIdx.Main.NativeParseLevelsReferenceBoundsSeed
open DynApproxIdx.Main.MeasuredSequence

theorem solution : DynApproxIdx.Main.NativeParseLevelsReferenceBoundsSeed.Spec := by
  intro H global j hj e he
  simp [DynApproxIdx.Main.MeasuredSequence.flatten] at he
