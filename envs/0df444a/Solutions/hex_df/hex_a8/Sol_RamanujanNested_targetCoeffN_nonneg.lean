-- Prove2me | solution 1 for RamanujanNested.targetCoeffN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:54:17.40919+00:00
-- url     : https://prove2.me/submissions/6616c03f-029f-40be-bff7-dc733b33ee24

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} {t : ℝ} (ht : 1 ≤ t) : 0 ≤ targetCoeffN n t := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  unfold targetCoeffN
  have h1 : (1:ℝ) ^ n ≤ t ^ n := pow_le_pow_left₀ (by norm_num) ht n
  rw [one_pow] at h1
  exact div_nonneg (by linarith) htpos.le
end RamanujanNested
