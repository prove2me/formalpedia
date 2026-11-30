-- Prove2me | solution 1 for Nikodym.LowerBound.map_sup_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:19.993128+00:00
-- url     : https://prove2.me/submissions/8a678f6c-96da-4bd5-881a-e90a68ff1ac7

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (g : MvPolynomial (Fin d) K) :
    I.map ι ⊔ Ideal.span {ι g} = (I ⊔ Ideal.span {g}).map ι := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
end Nikodym.LowerBound
