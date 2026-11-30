-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:34:03.41928+00:00
-- url     : https://prove2.me/submissions/dc3892eb-6be0-4535-acab-1ff9c2f029c6

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_94.hex_d4.Thm_Spinor_HyperbolicPresentation_exists_quadratic_eq_neg_one
import Theorems.hex_16.hex_a4.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.negativeChiralSpinorModule,
        P.negativeChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  exact P.negativeChiralSpinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
    hW (P.exists_quadratic_eq_neg_one hW)
end Spinor.HyperbolicPresentation
