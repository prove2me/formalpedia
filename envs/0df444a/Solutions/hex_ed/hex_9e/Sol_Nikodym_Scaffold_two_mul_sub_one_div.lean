-- Prove2me | solution 1 for Nikodym.Scaffold.two_mul_sub_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:06.192017+00:00
-- url     : https://prove2.me/submissions/366fb553-5696-4929-b101-ac4bde3c6da2

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count

set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
namespace Nikodym.Scaffold
theorem _root_.solution {n k : ℕ} :
    2 * (((k + 1 : ℕ) : ℝ) - 1) / (n : ℝ) = 2 * k / n := by
  push_cast
  ring
end Nikodym.Scaffold
