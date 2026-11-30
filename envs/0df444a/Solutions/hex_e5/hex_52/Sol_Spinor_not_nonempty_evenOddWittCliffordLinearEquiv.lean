-- Prove2me | solution 1 for Spinor.not_nonempty_evenOddWittCliffordLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:38.54883+00:00
-- url     : https://prove2.me/submissions/acbf890b-c7f1-4e5b-89c7-37203f8665f3

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_9c.hex_64.Thm_Spinor_HyperbolicPresentation_not_nonempty_evenOddCliffordLinearEquiv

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
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    letI := evenWittCliffordModule (K := K) Q e
    letI := oddWittCliffordModule (K := K) Q e
    ¬ Nonempty
      (evenWittExterior (K := K) Q ≃ₗ[CliffordAlgebra.even Q] oddWittExterior (K := K) Q) := by
  exact HyperbolicPresentation.not_nonempty_evenOddCliffordLinearEquiv
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e)
end Spinor
