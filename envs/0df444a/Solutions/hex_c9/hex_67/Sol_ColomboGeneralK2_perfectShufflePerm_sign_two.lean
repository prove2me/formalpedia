-- Prove2me | solution 1 for ColomboGeneralK2.perfectShufflePerm_sign_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:27.622263+00:00
-- url     : https://prove2.me/submissions/7dbab822-4505-47eb-8d73-27eb26467c50

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Theorems.hex_55.hex_e5.Thm_ColomboGeneralK2_perfectShufflePerm_sign

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
theorem _root_.solution :
    Equiv.Perm.sign (perfectShufflePerm 2) = -1 := by
  rw [perfectShufflePerm_sign]
  norm_num [Nat.choose]
end ColomboGeneralK2
