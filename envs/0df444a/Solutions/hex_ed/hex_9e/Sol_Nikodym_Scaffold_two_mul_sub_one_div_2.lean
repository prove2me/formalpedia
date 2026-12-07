-- Prove2me | solution 2 for Nikodym.Scaffold.two_mul_sub_one_div
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:55.88952+00:00
-- url     : https://prove2.me/submissions/d5a52d34-300e-4a46-90e7-0d2ed8d483a8

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
theorem solution {n k : ℕ} :
    2 * (((k + 1 : ℕ) : ℝ) - 1) / (n : ℝ) = 2 * k / n := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
