-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_comap_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:05:11.307588+00:00
-- url     : https://prove2.me/submissions/452dbeac-69a5-4515-9aad-7d1555313839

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
theorem _root_.solution :
    quotDim (I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)) =
      quotDim I := by
  have e : (MvPolynomial (Fin d) K ⧸
      I.comap (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)) ≃+*
        MvPolynomial (Fin d) K ⧸ I :=
    Ideal.quotientEquiv _ I (translate x).toRingEquiv
      (Ideal.map_comap_of_surjective
        (translate x : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K)
        (translate x).surjective I).symm
  unfold quotDim
  rw [ringKrullDim_eq_of_ringEquiv e]
end Nikodym.LowerBound
