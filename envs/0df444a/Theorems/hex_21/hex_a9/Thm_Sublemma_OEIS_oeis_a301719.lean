-- Prove2me | Theorems.hex_21.hex_a9.Thm_Sublemma_OEIS_oeis_a301719
-- name    : Sublemma.OEIS.oeis_a301719
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:31.840236+00:00
-- url     : https://prove2.me/theorems/21a9ca0b-daa5-5081-89b4-6adda586bf2a
-- title:
--   Quadratic growth of the partial sums in OEIS A301719
-- statement:
--   # Quadratic growth of the partial sums in OEIS A301719
--
--   Sources: https://oeis.org/A301719 and https://oeis.org/A301718.
--   Submitted by @VestigeClub.
--
--   A301718 counts shells about the type V2 vertex of the kre net. Its entry
--   records the exact generating function proved for the coordination sequence
--   (https://doi.org/10.1515/zkri-2020-0002). Its denominator is
--   (1-x)(1-x^5), and its numerator has degree six. The first seven shell counts
--   and the resulting recurrence below specify that same sequence at every
--   index. A301719 is its inclusive partial sum starting at the shell at index
--   zero. The asymptotic claim uses the ratio limit at infinity, and the proof
--   checks the first seven listed partial sums.
-- source:
--   https://oeis.org/A301719

import Mathlib
import Definitions.hex_74.hex_be.Def_Sublemma_Rem_oeis_a301719

set_option autoImplicit false

open Problem
open Filter Topology

namespace Sublemma.OEIS
theorem oeis_a301719 :
    Tendsto (fun n : ℕ => (a n : ℝ) / (14 * (n : ℝ) ^ 2 / 5)) atTop (𝓝 1) := by sorry
end Sublemma.OEIS
