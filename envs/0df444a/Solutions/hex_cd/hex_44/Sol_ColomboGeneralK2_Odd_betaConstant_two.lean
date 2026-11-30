-- Prove2me | solution 1 for ColomboGeneralK2.Odd.betaConstant_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:22:09.038872+00:00
-- url     : https://prove2.me/submissions/de16f23f-ea00-42b3-883d-ccfc8556f9ec

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution : betaConstant 2 = 30 := by
  norm_num [betaConstant, Nat.factorial]
end ColomboGeneralK2.Odd
