-- Prove2me | solution 1 for Nikodym.LowerBound.comap_translate_le_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:26.480237+00:00
-- url     : https://prove2.me/submissions/7d641bdc-b0c4-4754-bd50-36909e4a64fa

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (hx : I ≤ pointIdeal x) :
    I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) ≤
      idealOfVars (Fin d) K := by
  refine (Ideal.comap_mono hx).trans ?_
  rw [pointIdeal_eq_map, Ideal.comap_map_of_bijective
    (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K) (translate x).bijective]
end Nikodym.LowerBound
