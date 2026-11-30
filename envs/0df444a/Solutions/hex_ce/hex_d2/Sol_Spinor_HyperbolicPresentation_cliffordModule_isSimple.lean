-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.cliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:31:06.625066+00:00
-- url     : https://prove2.me/submissions/b34a72a5-e4d3-43d4-a03e-9a0e712275da

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_52.hex_ed.Thm_Spinor_hyperbolicCliffordAction_isSimpleModule


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    letI := P.cliffordModule
    IsSimpleModule (CliffordAlgebra Q) P.spinorModule := by
  exact hyperbolicCliffordAction_isSimpleModule (K := K) (Q := Q) (W := P.W) P.iso
end Spinor.HyperbolicPresentation
