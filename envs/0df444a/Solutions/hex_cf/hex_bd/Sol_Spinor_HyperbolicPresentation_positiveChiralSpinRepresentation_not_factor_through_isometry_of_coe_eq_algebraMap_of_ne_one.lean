-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:32:46.84414+00:00
-- url     : https://prove2.me/submissions/c3b0e135-e7aa-4e4c-a7f5-39a87aae765f

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_f2.hex_ba.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
import Theorems.hex_4f.hex_ab.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness
import Theorems.hex_0c.hex_70.Thm_Spinor_spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap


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
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.positiveChiralSpinorModule,
        P.positiveChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  apply P.positiveChiralSpinRepresentation_not_factor_through_isometry_of_kernel_witness x
  · exact spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap (Q := Q) x r hx
  · exact P.positiveChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one hW x r hx hr
end Spinor.HyperbolicPresentation
