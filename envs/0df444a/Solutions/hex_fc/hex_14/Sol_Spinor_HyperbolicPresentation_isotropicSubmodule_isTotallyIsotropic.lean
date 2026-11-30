-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.isotropicSubmodule_isTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:54.654046+00:00
-- url     : https://prove2.me/submissions/c4b3ad56-1ee8-4c8d-9190-cde0d3c121f1

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_c8.hex_af.Thm_Spinor_hyperbolicIsotropicSubmodule_isTotallyIsotropic


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
namespace Spinor.HyperbolicPresentation
theorem _root_.solution (P : HyperbolicPresentation Q) :
    Q.IsTotallyIsotropic (P.isotropicSubmodule) :=
  hyperbolicIsotropicSubmodule_isTotallyIsotropic (K := K) (Q := Q) (W := P.W) P.iso
end Spinor.HyperbolicPresentation
