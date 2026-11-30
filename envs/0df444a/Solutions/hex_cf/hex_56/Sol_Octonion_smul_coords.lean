-- Prove2me | solution 1 for Octonion.smul_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:30.842812+00:00
-- url     : https://prove2.me/submissions/a7b599f8-0727-4c36-9f18-0a54b29d694b

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (r : ℝ) (a : Octonion) (i : Fin 8) : (r • a).coords i = r * a.coords i := rfl
end Octonion
