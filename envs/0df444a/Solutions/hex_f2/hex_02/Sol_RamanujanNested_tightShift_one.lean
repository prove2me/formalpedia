-- Prove2me | solution 1 for RamanujanNested.tightShift_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:34:12.931974+00:00
-- url     : https://prove2.me/submissions/e350e22e-f323-47f0-a31c-22ea679c209b

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution : tightShift 1 = 0 := by
  have hr : Real.sqrt (5 * (1:ℝ) ^ 2 + 4) = 3 := by
    rw [show (5 * (1:ℝ) ^ 2 + 4) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold tightShift
  rw [hr]
  norm_num
end RamanujanNested
