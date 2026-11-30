-- Prove2me | solution 1 for Nikodym.LowerBound.map_ne_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:46:05.453448+00:00
-- url     : https://prove2.me/submissions/09e5f8ec-befa-4d2c-8584-cd9be291ede8

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_41.hex_55.Thm_Nikodym_LowerBound_map_eq_top_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) : I.map ι ≠ ⊤ ↔ I ≠ ⊤ :=
  (map_eq_top_iff I).not
end Nikodym.LowerBound
