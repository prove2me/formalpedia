-- Prove2me | solution 1 for Nikodym.Params.two_le_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:19.360136+00:00
-- url     : https://prove2.me/submissions/99752762-bce6-461f-86fc-bca0f50cba95

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_25.hex_53.Thm_Nikodym_Params_two_le_rpow_M

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) : 2 ≤ M n q :=
  (Nat.le_floor_iff' two_ne_zero).2 (two_le_rpow_M hn hh hq)
end Nikodym.Params
