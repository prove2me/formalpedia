-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_pow_le_jetIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:45:18.871052+00:00
-- url     : https://prove2.me/submissions/294eae1f-d6e8-44e7-920c-27aaabd1e4ac

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution : pointIdeal x ^ r ≤ jetIdeal I x r := le_sup_right
end Nikodym.LowerBound
