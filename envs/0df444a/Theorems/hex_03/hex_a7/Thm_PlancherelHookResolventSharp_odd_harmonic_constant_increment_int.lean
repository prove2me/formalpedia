-- Prove2me | Theorems.hex_03.hex_a7.Thm_PlancherelHookResolventSharp_odd_harmonic_constant_increment_int
-- name    : PlancherelHookResolventSharp.odd_harmonic_constant_increment_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:07:53.334391+00:00
-- url     : https://prove2.me/theorems/03a71c42-6f5e-5f78-a0a5-3e53d20853c9
-- title:
--   Odd harmonic constant increment int: Theorem 7: Universal odd-harmonic constant increment identity
-- statement:
--   Theorem 7: Universal odd-harmonic constant increment identity.
--       For all k : Int, 2 * (2 * k) = (2 * k + 1) + (2 * k - 1), i.e.
--       2k / ((2k - 1)(2k + 1)) = (1/2) * (1/(2k - 1) + 1/(2k + 1)),
--       which telescopes sum_{k=1}^{r-1} 2k/((2k-1)(2k+1)) = O_r - r/(2r - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.odd_harmonic_constant_increment_int` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L219-L225

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.odd_harmonic_constant_increment_int (k : Int) :
    2 * (2 * k) = (2 * k + 1) + (2 * k - 1) := by sorry
