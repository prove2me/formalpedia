-- Prove2me | solution 1 for Nikodym.Params.D_mul_Q_sq_le_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:27.264253+00:00
-- url     : https://prove2.me/submissions/93137566-3258-4907-84e4-f20525c6b18a

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_a2.hex_77.Thm_Nikodym_Params_le_M_of_pow_le
import Theorems.hex_78.hex_6f.Thm_Nikodym_Params_D_mul_Q_sq_pow_le

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    D n q i * Q n q i ^ 2 ≤ M n q :=
  le_M_of_pow_le hn (D_mul_Q_sq_pow_le hn hq hi)
end Nikodym.Params
