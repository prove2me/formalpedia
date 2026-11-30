-- Prove2me | solution 1 for Nikodym.LowerBound.map_jetIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:57:13.448291+00:00
-- url     : https://prove2.me/submissions/0b74ee3b-9003-4036-9de1-d16b7562c364

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_bb.hex_0e.Thm_Nikodym_LowerBound_map_pointIdeal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ) :
    (jetIdeal I x r).map ι = jetIdeal (I.map ι) (fun i ↦ algebraMap K K' (x i)) r := by
  rw [jetIdeal, jetIdeal, Ideal.map_sup, Ideal.map_pow, map_pointIdeal]
end Nikodym.LowerBound
