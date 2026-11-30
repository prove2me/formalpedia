-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.Z_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:46:05.012505+00:00
-- url     : https://prove2.me/submissions/2cd08ff9-b7f1-45ad-a518-65639b038dd4

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_40.hex_b9.Thm_SumsDifferences_GridClosedForm_B_split
public import Theorems.hex_b9.hex_fc.Thm_SumsDifferences_GridClosedForm_B_zero_succ

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (k : ℕ) : Z k = 1 - k * B 0 k := by
  have h1 := B_split 0 k
  have h2 := B_zero_succ k
  unfold Z; linarith
end SumsDifferences.GridClosedForm
