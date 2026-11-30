-- Prove2me | solution 1 for ThreeSum.LightPrimePool.size_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:47:01.617409+00:00
-- url     : https://prove2.me/submissions/9584a9f6-9b5f-4ef8-b0d3-4cf45e7e3ae9

import Definitions.hex_1d.hex_36.Def_Submission_ThreeSum_LightPrimality
import Definitions.hex_f2.hex_33.Def_Submission_ThreeSum_PrimeDensity
import Definitions.hex_e4.hex_e4.Def_Submission_ThreeSum_WeightedScore
import Mathlib.NumberTheory.Bertrand
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_LightPrimePool
import Theorems.hex_a2.hex_9c.Thm_ThreeSum_LightPrimePool_values_nonempty

set_option autoImplicit false
open ThreeSum ThreeSum.LightPrimePool
open Light
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ThreeSum.LightPrimePool
theorem _root_.solution {y : ℕ} (hy : 0 < y) : 0 < size y :=
  List.length_pos_iff.mpr (values_nonempty hy)
end ThreeSum.LightPrimePool
