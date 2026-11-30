-- Prove2me | solution 1 for Nikodym.Params.D_le_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:07:00.511755+00:00
-- url     : https://prove2.me/submissions/c61bcf58-4102-435a-a5e6-c5d7b4f588a2

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_a2.hex_77.Thm_Nikodym_Params_le_M_of_pow_le
import Theorems.hex_e6.hex_b2.Thm_P2M_Nikodym_Params_D_pow_le__75d9f20374df

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) : D n q i ≤ M n q :=
  le_M_of_pow_le hn (D_pow_le' hn hq hi)
end Nikodym.Params
