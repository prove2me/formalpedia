-- Prove2me | solution 1 for RamanujanNested.targetCoeff_ratio_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:56.822801+00:00
-- url     : https://prove2.me/submissions/f95d650d-172f-4e09-b693-a52e77f847ac

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {t : ℝ} (ht : 1 ≤ t) : targetCoeff t / t < 1 := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  rw [div_lt_one htpos]
  unfold targetCoeff
  have : 0 < 1 / t := by positivity
  linarith
end RamanujanNested
