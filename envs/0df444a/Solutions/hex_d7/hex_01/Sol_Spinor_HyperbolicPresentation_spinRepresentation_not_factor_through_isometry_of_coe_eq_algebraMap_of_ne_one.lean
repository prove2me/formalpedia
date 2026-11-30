-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_coe_eq_algebraMap_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:32:29.004139+00:00
-- url     : https://prove2.me/submissions/58da77d2-3745-4ce0-ac15-6030259abda7

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_20.hex_89.Thm_Spinor_HyperbolicPresentation_spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
import Theorems.hex_47.hex_56.Thm_Spinor_HyperbolicPresentation_spinRepresentation_not_factor_through_isometry_of_kernel_witness
import Theorems.hex_0c.hex_70.Thm_Spinor_spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap
import Theorems.hex_6f.hex_0d.Thm_Spinor_spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
import Theorems.hex_f5.hex_85.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_kernel_witness


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution
    [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.spinorModule,
        P.spinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  apply spinRepresentation_not_factor_through_isometry_of_kernel_witness (K := K) (Q := Q) P x
  · exact spinIsometryRepresentation_eq_one_of_coe_eq_algebraMap (Q := Q) x r hx
  · exact spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one (K := K) (Q := Q) P x r hx hr
end Spinor.HyperbolicPresentation
