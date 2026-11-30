-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.negativeChiralCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:31:07.199173+00:00
-- url     : https://prove2.me/submissions/a37d9e04-5ea9-4575-96fe-87e0f274a2a4

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_82.hex_5c.Thm_Spinor_HyperbolicPresentation_oddCliffordModule_isSimple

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
theorem _root_.solution (P : HyperbolicPresentation Q)
    (hW : 0 < Module.finrank K P.W) :
    letI := P.negativeChiralCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.negativeChiralSpinorModule := by
  letI := P.negativeChiralCliffordModule
  letI := P.oddCliffordModule
  haveI : IsSimpleModule (CliffordAlgebra.even Q) P.oddSpinorModule :=
    P.oddCliffordModule_isSimple hW
  exact IsSimpleModule.congr (P.negativeChiralCliffordLinearEquivOdd)
end Spinor.HyperbolicPresentation
