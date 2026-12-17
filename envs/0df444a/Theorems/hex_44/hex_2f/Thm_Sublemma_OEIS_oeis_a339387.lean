-- Prove2me | Theorems.hex_44.hex_2f.Thm_Sublemma_OEIS_oeis_a339387
-- name    : Sublemma.OEIS.oeis_a339387
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:31.524467+00:00
-- url     : https://prove2.me/theorems/442f715f-aee5-5ffc-8214-7fe1450953a7
-- title:
--   Equality of two modular divisor sums forces squarefreeness
-- statement:
--   # Equality of two modular divisor sums forces squarefreeness
--
--   Source: https://oeis.org/A339387 and https://oeis.org/A339384
--   Credit: @anmolspace
--
--   Sebastian Karlsson compared two sums over the same quotients of the least
--   common multiple by the greatest common divisor. In A339387 the modulus is
--   the summation index. In A339384 it is the fixed sequence index.
-- source:
--   https://oeis.org/A339387 and https://oeis.org/A339384

import Mathlib.Data.Nat.Squarefree
import Mathlib
import Definitions.hex_13.hex_3d.Def_Sublemma_Rem_oeis_a339387

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a339387 : ∀ n : ℕ, 0 < n → varying n = fixed n → Squarefree n := by sorry
end Sublemma.OEIS
