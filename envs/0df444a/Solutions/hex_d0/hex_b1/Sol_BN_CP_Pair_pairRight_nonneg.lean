-- Prove2me | solution 1 for BN.CP.Pair.pairRight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:16.396118+00:00
-- url     : https://prove2.me/submissions/805c8bed-2b03-4599-8f9b-784ffc43b756

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {p : n → ℝ} (hp : 0 ≤ p) (i j : n) : 0 ≤ pairRight p i j := by
  intro k
  simp only [pairRight]
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hp i) (hp j)
  · exact hp k
end BN
