-- Prove2me | Theorems.hex_36.hex_a2.Thm_Sublemma_MO_mo_311345
-- name    : Sublemma.MO.mo_311345
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:17.346136+00:00
-- url     : https://prove2.me/theorems/36a29da7-0644-5685-a8e0-4554d16f81cd
-- title:
--   The polynomial basis 1, x, x^2+2, x^3+3x, x^4+4x^2+6, ...
-- statement:
--   # The polynomial basis 1, x, x^2+2, x^3+3x, x^4+4x^2+6, ...
--   The question lists the polynomials 1, x, x^2+2, x^3+3x, x^4+4x^2+6, x^5+5x^3+10x,
--   x^6+6x^4+15x^2+20 and notes that their coefficients are the rows of Pascal's triangle,
--   i.e. the n-th one is the sum over j with 2j <= n of binomial(n, j) * x^(n-2j).
--   This file defines the family by that binomial formula and checks that it reproduces
--   the seven listed polynomials (degrees 0 to 6). Only these listed cases are formalized;
--   the question itself (naming the family) is not a mathematical claim.
--
--   Source: https://mathoverflow.net/questions/311345
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/311345

import Mathlib
import Definitions.hex_1e.hex_2b.Def_Sublemma_Rem_mo_311345

set_option autoImplicit false

open Problem
open Polynomial

namespace Sublemma.MO
theorem mo_311345 :
    P 0 = 1 ∧ P 1 = X ∧ P 2 = X ^ 2 + 2 ∧ P 3 = X ^ 3 + 3 * X ∧
    P 4 = X ^ 4 + 4 * X ^ 2 + 6 ∧ P 5 = X ^ 5 + 5 * X ^ 3 + 10 * X ∧
    P 6 = X ^ 6 + 6 * X ^ 4 + 15 * X ^ 2 + 20 := by sorry
end Sublemma.MO
