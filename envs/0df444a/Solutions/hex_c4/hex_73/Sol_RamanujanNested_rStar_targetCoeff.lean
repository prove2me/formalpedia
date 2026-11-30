-- Prove2me | solution 1 for RamanujanNested.rStar_targetCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:55:38.474404+00:00
-- url     : https://prove2.me/submissions/f767719e-81f9-4b00-91db-1e8c2502c542

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {t : ℝ} (ht : 1 ≤ t) : rStar (targetCoeff t) = t := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  unfold rStar targetCoeff
  have hkey : (t - 1 / t) ^ 2 + 4 = (t + 1 / t) ^ 2 := by
    field_simp
    ring
  rw [hkey]
  have hnn : 0 ≤ t + 1 / t := by positivity
  rw [Real.sqrt_sq hnn]
  ring
end RamanujanNested
