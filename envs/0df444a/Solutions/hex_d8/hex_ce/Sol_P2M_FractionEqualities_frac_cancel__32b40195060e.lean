-- Prove2me | solution 1 for P2M_FractionEqualities_frac_cancel__32b40195060e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:53.441849+00:00
-- url     : https://prove2.me/submissions/8661880e-e62e-4ca6-9467-4a92e18f83ff

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Theorems.hex_fa.hex_01.Thm_FractionEqualities_frac_cancel

set_option autoImplicit true
open FractionEqualities
namespace FractionEqualities
theorem _root_.solution {a b c : ℝ} (hb : b ≠ 0) : (b / a) * (c / b) = c / a := by
  rw [mul_comm]
  exact frac_cancel hb
end FractionEqualities
