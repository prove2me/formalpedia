-- Prove2me | Theorems.hex_28.hex_75.Thm_Sublemma_MO_mo_420184
-- name    : Sublemma.MO.mo_420184
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:54:01.824796+00:00
-- url     : https://prove2.me/theorems/2875b02e-e7d2-5a61-9535-d3973e96a14c
-- title:
--   Families of sets with parity conditions
-- statement:
--   # Families of sets with parity conditions
--
--   Source: https://mathoverflow.net/questions/420184
--   Credit: @zarnab222-dev
--
--   A family S of subsets of [n] belongs to F_n when, for every X in S, the number of Y in S with
--   X a subset of Y (Y = X included) is odd. The source tabulates the first values of |F_n|:
--   2, 3, 7, 43 for n = 0, 1, 2, 3. This states those four table entries (n <= 3 only).
--   The ground set [n] is Fin n, so a family is a Finset (Finset (Fin n)); the empty family counts.
-- source:
--   https://mathoverflow.net/questions/420184

import Mathlib
import Definitions.hex_47.hex_a7.Def_Sublemma_Rem_mo_420184

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_420184 : (F 0).card = 2 ∧ (F 1).card = 3 ∧ (F 2).card = 7 ∧ (F 3).card = 43 := by sorry
end Sublemma.MO
