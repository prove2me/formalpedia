-- Prove2me | solution 1 for Nikodym.LowerBound.eval_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:56:03.901198+00:00
-- url     : https://prove2.me/submissions/6fb3bd21-ab62-48cc-b5cb-3e1b732a7a02

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (x : Fin d → K) : Function.Surjective (eval x) := fun a ↦
  ⟨C a, eval_C a⟩
end Nikodym.LowerBound
