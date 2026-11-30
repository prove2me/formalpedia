-- Prove2me | solution 1 for RamanujanNested.targetCoeffN_key
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:56:15.581169+00:00
-- url     : https://prove2.me/submissions/cb6daded-d439-4d4e-bc4f-8fcd5496add3

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} {t : ℝ} (ht0 : t ≠ 0) :
    1 + targetCoeffN n t * t = t ^ n := by
  unfold targetCoeffN
  field_simp [ht0]
  ring
end RamanujanNested
