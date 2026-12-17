-- Prove2me | Theorems.hex_46.hex_13.Thm_Sublemma_OEIS_oeis_a335012
-- name    : Sublemma.OEIS.oeis_a335012
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:40.495846+00:00
-- url     : https://prove2.me/theorems/461331d8-f1fa-5122-9db8-d25759f2eb69
-- title:
--   Repunit remainders and long-period primes
-- statement:
--   # Repunit remainders and long-period primes
--
--   Source: Sen-Peng Eu, OEIS A335012 (2020), and the definition of the long
--   period primes in A006883, OEIS Foundation, CC BY-SA 4.0.
--   The index starts at 1. The first repunit has a single digit. A006883
--   includes 2 because the decimal expansion 0.5000... has periodic tail 0.
-- source:
--   https://oeis.org/A335012

import Mathlib
import Definitions.hex_85.hex_e2.Def_Sublemma_Rem_oeis_a335012

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a335012 : ∀ n : ℕ, 0<n → (countRemainders n = n-1 ↔ isLongPeriodPrime n) := by sorry
end Sublemma.OEIS
