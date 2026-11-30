-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.wittFactorOfIsCompl_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:25.66156+00:00
-- url     : https://prove2.me/submissions/06290cf8-93d8-4f85-9e66-2f1227b1102a

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
namespace Spinor.HyperbolicPresentation
theorem _root_.solution
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    (wittFactorOfIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).iso =
      let eW := QuadraticForm.orthogonalAmbientWittSubspaceEquivOfIsCompl (K := K) Q W U
      (QuadraticForm.orthogonalAmbientWittResidualSplitIsometryEquivOfIsCompl
        (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).trans
        (QuadraticForm.dualProdIsometry (R := K) eW.symm) := rfl
end Spinor.HyperbolicPresentation
