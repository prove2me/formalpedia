-- Prove2me | Theorems.hex_1a.hex_d2.Thm_Sublemma_MO_mo_269368
-- name    : Sublemma.MO.mo_269368
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:34.393951+00:00
-- url     : https://prove2.me/theorems/1ad23857-f799-5175-86d6-93036c68f5be
-- title:
--   Fixed points x = g^x modulo a prime
-- statement:
--   # Fixed points x = g^x modulo a prime
--
--   For an odd prime `p` and a generator `g` of `(Z/pZ)^*`, question 1 asks for the number of
--   `x` in `{2, ..., p-2}` with `x = g^x (mod p)`, and question 2 how this count depends on `g`.
--   This statement formalizes only explicit small cases for `p` in {5, 7, 11, 13, 17}: for each
--   generator `g` listed, `g` really generates the unit group modulo `p` and the count `fixCount p g`
--   equals the listed value. It gives no general formula and no dependence on `g` beyond these data.
--
--   Source: https://mathoverflow.net/questions/269368
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   Formalization notes: `IsGen p g` says every nonzero residue mod `p` is a power `g^k` with
--   `k < p - 1` (computed in the naturals); the listed triples are (p, g, count), covering ALL generators `g` with `2 <= g < p`
--   of each of the five primes.
-- source:
--   https://mathoverflow.net/questions/269368

import Mathlib
import Definitions.hex_dd.hex_ec.Def_Sublemma_Rem_mo_269368

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_269368 : ∀ t ∈ ([(5, 2, 1), (5, 3, 0), (7, 3, 3), (7, 5, 0), (11, 2, 1), (11, 6, 0),
      (11, 7, 0), (11, 8, 1), (13, 2, 1), (13, 6, 2), (13, 7, 0), (13, 11, 1), (17, 3, 1),
      (17, 5, 1), (17, 6, 2), (17, 7, 2), (17, 10, 1), (17, 11, 2), (17, 12, 1), (17, 14, 0)] :
      List (ℕ × ℕ × ℕ)), IsGen t.1 t.2.1 ∧ fixCount t.1 t.2.1 = t.2.2 := by sorry
end Sublemma.MO
