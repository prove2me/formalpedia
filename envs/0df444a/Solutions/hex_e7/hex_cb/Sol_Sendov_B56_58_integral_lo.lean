-- Prove2me | solution 1 for Sendov.B56_58.integral_lo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:45:35.81089+00:00
-- url     : https://prove2.me/submissions/52fbd16f-2059-4643-8343-148195361eb9

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_7d.hex_01.Def_Sendov_FiniteRange_Degree56_58
import Theorems.hex_3f.hex_36.Thm_Sendov_B56_58_pev_Nmomc
import Theorems.hex_c8.hex_c3.Thm_Sendov_integral_moment_packed


set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B56_58
namespace Sendov.B56_58
theorem _root_.solution (α : ℝ) (hα : 0 ≤ α) :
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q 56 α t ^ 26)
      = pev Nmomc α / ((Lc : ℝ) * (2 * M 56 * (3 + α)) ^ 26) :=
  integral_moment_packed 56 26 (by norm_num) α hα Lc (by norm_num [Lc]) Nmomc
    (by decide) (pev_Nmomc α)
end Sendov.B56_58
