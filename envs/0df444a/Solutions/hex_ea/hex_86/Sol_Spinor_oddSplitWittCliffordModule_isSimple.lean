-- Prove2me | solution 1 for Spinor.oddSplitWittCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:12.822745+00:00
-- url     : https://prove2.me/submissions/ecb9f580-3d4b-46af-bfba-3effe7fc4f23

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
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (hW : 0 < Module.finrank K Q.wittSubspace) :
    letI := oddSplitWittCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra.even Q) (oddWittExterior (K := K) Q) := by
  exact HyperbolicPresentation.oddCliffordModule_isSimple
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit) hW
end Spinor
