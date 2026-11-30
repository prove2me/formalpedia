-- Prove2me | solution 1 for Nikodym.two_pow_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:22.350554+00:00
-- url     : https://prove2.me/submissions/772abb29-5ab3-4c52-a43e-c6672e05602d

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution (m : ℕ) : (1 : ℝ) ≤ 2 ^ m :=
  one_le_pow₀ one_le_two
end Nikodym
