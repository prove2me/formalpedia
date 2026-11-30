-- Prove2me | solution 1 for ColomboGeneralK2.sumSideEquiv_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:33.081196+00:00
-- url     : https://prove2.me/submissions/adb39b97-51e7-47f6-916f-d4207d61ab06

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
theorem _root_.solution (m : Nat) (q : Fin m) :
    sumSideEquiv m (Sum.inl q) = (q, 0) :=
  rfl
end ColomboGeneralK2
