-- Prove2me | solution 1 for Nikodym.Params.D_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:54:32.833181+00:00
-- url     : https://prove2.me/submissions/d7bcd990-b842-45fa-a4a3-821d20696ecc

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
theorem _root_.solution {i : ℕ} (hi : 1 ≤ i) : D n q (i + 1) = D n q i * Q n q i :=
  prod_Ico_succ_top hi _
end Nikodym.Params
