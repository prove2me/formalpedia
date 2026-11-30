-- Prove2me | solution 1 for Nikodym.LowerBound.gridPoly_monic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:53.435797+00:00
-- url     : https://prove2.me/submissions/196e7e03-0920-49ba-9392-56f8f2e14a78

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : (gridPoly F K).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
end Nikodym.LowerBound
