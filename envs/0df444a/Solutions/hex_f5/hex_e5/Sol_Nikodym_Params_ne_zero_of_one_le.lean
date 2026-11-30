-- Prove2me | solution 1 for Nikodym.Params.ne_zero_of_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:58:38.839202+00:00
-- url     : https://prove2.me/submissions/16ec486c-633d-43d3-b4b2-d83c790eb402

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) : m ≠ 0 :=
  Nat.one_le_iff_ne_zero.mp hm
end Nikodym.Params
