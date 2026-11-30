-- Prove2me | solution 1 for Spinor.wittIndex_prodNeg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:24.355173+00:00
-- url     : https://prove2.me/submissions/f7839a84-bc00-4cad-824c-107d685dea00

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Theorems.hex_fd.hex_6d.Thm_Spinor_HyperbolicPresentation_wittIndex_eq_finrank


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    QuadraticForm.wittIndex (((Q.prod <| -Q) : QuadraticForm K (V × V))) = Module.finrank K V := by
  rw [HyperbolicPresentation.wittIndex_eq_finrank
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (P := prodNegPresentation (K := K) (V := V) Q hQ)]
  exact finrank_diagSubmodule (K := K) (V := V)
end Spinor
