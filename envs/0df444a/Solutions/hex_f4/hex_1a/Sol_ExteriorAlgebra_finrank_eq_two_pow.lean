-- Prove2me | solution 1 for ExteriorAlgebra.finrank_eq_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:01.693726+00:00
-- url     : https://prove2.me/submissions/57ba2a67-e64c-4c46-b295-171ccaa3197f

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel

set_option autoImplicit false
open ExteriorAlgebra
open Classical
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ExteriorAlgebra
theorem _root_.solution :
    Module.finrank K (ExteriorAlgebra K M) = 2 ^ Module.finrank K M := by
  let I := Module.Free.ChooseBasisIndex K M
  letI : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let b : Module.Basis I K M := Module.Free.chooseBasis K M
  calc
    Module.finrank K (ExteriorAlgebra K M) = Fintype.card (Finset I) :=
      Module.finrank_eq_card_basis b.ExteriorAlgebra
    _ = 2 ^ Fintype.card I := Fintype.card_finset
    _ = 2 ^ Module.finrank K M := by rw [Module.finrank_eq_card_basis b]
end ExteriorAlgebra
