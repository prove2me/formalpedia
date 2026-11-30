-- Prove2me | solution 1 for Nikodym.Params.Q_dvd_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:39.064542+00:00
-- url     : https://prove2.me/submissions/f9773eee-8603-4871-ad7d-68bccbedefc7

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
theorem _root_.solution {j i : ℕ} (hj : 1 ≤ j) (hji : j < i) : Q n q j ∣ D n q i :=
  dvd_prod_of_mem _ (mem_Ico.2 ⟨hj, hji⟩)
end Nikodym.Params
