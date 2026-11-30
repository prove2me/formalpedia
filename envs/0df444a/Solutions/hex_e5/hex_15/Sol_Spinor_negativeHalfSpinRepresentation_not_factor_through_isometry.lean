-- Prove2me | solution 1 for Spinor.negativeHalfSpinRepresentation_not_factor_through_isometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:44.460061+00:00
-- url     : https://prove2.me/submissions/33acf3a6-c0a2-436f-bca2-48d927afc821

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_e1.hex_03.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (hW : 0 < Q.wittIndex) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K (negativeHalfSpinorModule (K := K) Q),
        negativeHalfSpinRepresentation (K := K) Q hQ hsplit =
          ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  have hW' : 0 < Module.finrank K (splitWittPresentation (K := K) Q hQ hsplit).W := by
    change 0 < Module.finrank K Q.wittSubspace
    rwa [Q.finrank_wittSubspace]
  exact HyperbolicPresentation.negativeChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
    hW'
end Spinor
