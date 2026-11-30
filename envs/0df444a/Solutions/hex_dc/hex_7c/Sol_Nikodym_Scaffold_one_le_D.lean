-- Prove2me | solution 1 for Nikodym.Scaffold.one_le_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:38.51153+00:00
-- url     : https://prove2.me/submissions/5781f734-8b75-42b7-a64d-908c027eaa17

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_00.hex_7a.Thm_Nikodym_Scaffold_D_pos

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) (i : Fin k) : 1 ≤ D Q i :=
  D_pos Q hQ i
end Nikodym.Scaffold
